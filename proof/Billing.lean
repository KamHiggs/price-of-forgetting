import Repair

/-! Turn the frontier into a certificate for a supplied price list.
    none means protected. A bill of none means an inadmissible recall. -/
namespace Billing
open Handoff
abbrev Line := Nat × Nat × Nat
abbrev Rates := Nat → Nat → Bool → Bool → Option Nat

def lines : List Line :=
  (List.range 2).flatMap fun a =>
    ((List.range 9).filter (fun b => decide (a<b))).flatMap fun b =>
      (List.range 4).map fun r => (a,b,r)

def valid (e : Line) : Prop := Legacy e.1 e.2.1 e.2.2

theorem valid_lines : ∀ e ∈ lines, valid e := by
  intro e h
  simp [lines] at h
  obtain ⟨a,l,b,⟨u,w⟩,r,t,eq⟩ := h
  subst e
  exact ⟨l,w,show b ≤ 8 by omega,t⟩

def add (p q : Option Nat) : Option Nat :=
  match p,q with
  | some x,some y => some (x+y)
  | _,_ => none

def charge (cost : Rates) (T U : Table) (e : Line) : Option Nat :=
  let (a,b,r) := e
  if T r a = U r a ∧ T r b = U r b then some 0
  else cost a b (T r a) (T r b)

def subtotal (cost : Rates) (T U : Table) : List Line → Option Nat
  | [] => some 0
  | e::es => add (charge cost T U e) (subtotal cost T U es)

def bill (cost : Rates) (T U : Table) := subtotal cost T U lines

theorem cheaper {T U V : Table} {cost : Rates}
    (sub : ∀ a b r, Legacy a b r → affected T V a b r → affected T U a b r)
    {n : Nat} (paid : bill cost T U = some n) :
    ∃ m, bill cost T V = some m ∧ m ≤ n := by
  have mono (es : List Line) (ok : ∀ e ∈ es, valid e) (i : Nat)
      (h : subtotal cost T U es = some i) :
      ∃ j, subtotal cost T V es = some j ∧ j ≤ i := by
    induction es generalizing i with
    | nil => exact ⟨0,rfl,Nat.zero_le _⟩
    | cons e es ih =>
      obtain ⟨a,b,r⟩ := e
      have v : Legacy a b r := ok (a,b,r) (by simp)
      rw [subtotal] at h ⊢
      cases cur : charge cost T U (a,b,r) with
      | none => simp [cur,add] at h
      | some x =>
        cases rest : subtotal cost T U es with
        | none => simp [cur,rest,add] at h
        | some y =>
          simp [cur,rest,add] at h
          obtain ⟨z,eq,le⟩ := ih (fun e he => ok e (by simp [he])) y rest
          have single : ∃ k, charge cost T V (a,b,r) = some k ∧ k ≤ x := by
            by_cases keep : T r a = V r a ∧ T r b = V r b
            · exact ⟨0,by simp [charge,keep],Nat.zero_le _⟩
            have lost : affected T V a b r := by unfold affected; grind
            have old := sub _ _ _ v lost
            have bad : ¬(T r a = U r a ∧ T r b = U r b) := by unfold affected at old; grind
            exact ⟨x,by simpa [charge,keep,bad] using cur,Nat.le_refl _⟩
          obtain ⟨k,ck,lk⟩ := single
          exact ⟨k+z,by rw [ck,eq]; rfl,by omega⟩
  exact mono lines valid_lines n paid

def atLeast (n : Nat) (b : Option Nat) : Bool :=
  match b with
  | none => true
  | some x => decide (n ≤ x)

def optimal (cost : Rates) (T U : Table) (n : Nat) :=
  Complete U 8 8 ∧ bill cost T U = some n ∧
    ∀ V m, Complete V 8 8 → bill cost T V = some m → n ≤ m

theorem certify {cost : Rates} {T U : Table} {n : Nat}
    (old : Stage T 4 0 8) (ok : Complete U 8 8) (paid : bill cost T U = some n)
    (test : ∀ p : Fin 9, ∀ r : Fin 4, 2 ≤ p.val →
      atLeast n (bill cost T (repair T p.val r.val))) :
    optimal cost T U n := by
  refine ⟨ok,paid,?_⟩
  intro V m works vm
  obtain ⟨p,r,l,u,h,_,subset⟩ := frontier old works
  obtain ⟨k,eq,le⟩ := cheaper subset vm
  have t := test ⟨p,by omega⟩ ⟨r,h⟩ l
  change atLeast n (bill cost T (repair T p r)) = true at t
  simp [eq,atLeast] at t
  omega
end Billing
