import Example

/-! Connect the combinatorics to the public observable triple and show
    why a single unretired copy can defeat the proposed decoder. -/
namespace Meaning
open Handoff Instance

inductive Basis where | primary | backup | reserve (id : Nat) | none
  deriving DecidableEq

structure Output where
  ready : Bool
  basis : Basis
  inspect : Bool
  deriving DecidableEq

def evaluate (id : Nat) (bit : Bool) (xs : List Event) : Output :=
  if Event.dropA ∉ xs then ⟨true,.primary,false⟩
  else if Event.dropB ∉ xs then ⟨true,.backup,false⟩
  else if bit then ⟨true,.reserve id,false⟩ else ⟨false,.none,true⟩

theorem change_iff (i : Nat) (x y : Bool) (xs : List Event) :
    evaluate i x xs ≠ evaluate i y xs ↔
    x ≠ y ∧ Event.dropA ∈ xs ∧ Event.dropB ∈ xs := by
  by_cases a : Event.dropA ∈ xs <;> by_cases b : Event.dropB ∈ xs <;>
    cases x <;> cases y <;> simp [evaluate,a,b]

theorem full_iff (T : Table) (n a b : Nat) :
    (∀ x y, ∃ r, r<n ∧ ∀ xs : List Event, xs.length ≤ 2 →
      evaluate a (T r a) xs = evaluate a x xs ∧
      evaluate b (T r b) xs = evaluate b y xs) ↔ Covers T n a b := by
  constructor
  · intro h x y
    obtain ⟨r,l,e⟩ := h x y
    have test := e [.dropA,.dropB] (by decide)
    have unique (i : Nat) (p q : Bool)
        (f : evaluate i p [.dropA,.dropB] = evaluate i q [.dropA,.dropB]) : p=q := by
      cases p <;> cases q <;> simp [evaluate] at f ⊢
    exact ⟨r,l,unique _ _ _ test.1,unique _ _ _ test.2⟩
  · intro h x y
    obtain ⟨r,l,p,q⟩ := h x y
    exact ⟨r,l,fun _ _ => by rw [p,q]; exact ⟨rfl,rfl⟩⟩

/-- Charging an old edge/row has exactly this operational interpretation. -/
theorem affected_iff (T U : Table) (a b r : Nat) :
    affected T U a b r ↔ ∃ i xs, (i=a ∨ i=b) ∧ xs.length ≤ 2 ∧
      evaluate i (T r i) xs ≠ evaluate i (U r i) xs := by
  constructor
  · intro e
    rcases e with l|h
    · exact ⟨a,[.dropA,.dropB],Or.inl rfl,by decide,(change_iff _ _ _ _).mpr ⟨l,by simp⟩⟩
    · exact ⟨b,[.dropA,.dropB],Or.inr rfl,by decide,(change_iff _ _ _ _).mpr ⟨h,by simp⟩⟩
  · rintro ⟨i,xs,eq,_,diff⟩
    have bad := ((change_iff _ _ _ _).mp diff).1
    rcases eq with h|h <;> subst i
    · exact Or.inl bad
    · exact Or.inr bad

/-- An old edge's four statuses and four row numbers are in bijection. -/
theorem no_unused {T : Table} {a b : Nat} (edge : Covers T 4 a b) :
    ∃ e : Bool → Bool → Fin 4,
      (∀ x y, T (e x y) a = x ∧ T (e x y) b = y) ∧
      (∀ r : Fin 4, e (T r a) (T r b) = r) := by
  classical
  have get (x y : Bool) : ∃ r : Fin 4, T r a = x ∧ T r b = y := by
    obtain ⟨r,l,h⟩ := edge x y
    exact ⟨⟨r,l⟩,h⟩
  let e := fun x y => Classical.choose (get x y)
  have valid (x y) : T (e x y) a = x ∧ T (e x y) b = y := Classical.choose_spec (get x y)
  refine ⟨e,valid,?_⟩
  intro r
  have inj : ∀ x y u v, e x y = e u v → x = u ∧ y = v := by
    intro x y u v same
    have h := valid x y
    rw [same] at h
    exact ⟨h.1.symm.trans (valid u v).1,h.2.symm.trans (valid u v).2⟩
  obtain ⟨x,y,eq⟩ := hits_all e inj r
  have h := valid x y
  rw [eq] at h
  rw [h.1,h.2,eq]

/-- Even a receiver with arbitrary code, seeing the ID, word and trace,
    cannot recover two incompatible answers with no generation signal. -/
theorem stale_copy :
    original 2 0 = true ∧ original 2 6 = true ∧
    proposal 2 0 = true ∧ proposal 2 6 = false ∧
    proposal 4 0 = true ∧ proposal 4 6 = true ∧
    ¬ ∃ d : Nat → Nat → List Event → Output, ∀ xs : List Event, xs.length ≤ 2 →
        d 6 2 xs = evaluate 6 (original 2 6) xs ∧
        d 6 2 xs = evaluate 6 (proposal 2 6) xs := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨d,h⟩
  obtain ⟨a,b⟩ := h [.dropA,.dropB] (by decide)
  have neq : evaluate 6 (original 2 6) [.dropA,.dropB] ≠
      evaluate 6 (proposal 2 6) [.dropA,.dropB] := by decide +kernel
  exact neq (a.symm.trans b)
end Meaning
