import Prism

/-! A new lower bound past saturation, derived from two prism projections. -/
namespace Prism
open Handoff Cube Family Classical
noncomputable section

theorem single {T U : Table} {last i r : Nat} (leaf : Leaf last i)
    (old : Stage T 4 0 last) (hr : r<4) (d : T r i ≠ U r i)
    (one : ∀ j, j<4 → j≠r → T j i=U j i) :
    member T U last (T r 0) i := by
  let v := twist U (T 0) r i
  obtain ⟨e,_,enc⟩ := Meaning.no_unused (old.2 i leaf.1 leaf.2).1
  refine ⟨leaf,if v then 2 else 0,by split <;> decide,?_⟩
  intro j lj
  by_cases jr : j=r
  · subst j
    change v = _
    cases v <;> simp
  have keep := one j lj jr
  by_cases h : T j 0 = T r 0
  · have neq : T j i ≠ T r i := by
      intro l
      have a := enc ⟨j,lj⟩
      change e (T j 0) (T j i) = _ at a
      rw [h,l] at a
      exact jr (congrArg Fin.val (a.symm.trans (enc ⟨r,hr⟩)))
    have flip : twist U (T 0) j i = v := by
      unfold v twist
      rw [← keep]
      cases a : T j i <;> cases b : T r i <;> cases c : U r i <;>
        simp [a,b,c] at neq d ⊢
    rw [flip]
    cases v <;> simp [h]
  · simp [twist,norm,h,keep]

def credit (T U : Table) (last i : Nat) :=
  (if member T U last false i then 1 else 0) +
  (if member T U last true i then 1 else 0)

theorem local_credits {T U : Table} {last i : Nat} (leaf : Leaf last i)
    (old : Stage T 4 0 last) :
    4 ≤ 2 * credit T U last i + losses T U 0 i + losses T U 1 i := by
  by_cases edit : ∃ r, r<4 ∧ T r i ≠ U r i
  · obtain ⟨r,hr,x⟩ := edit
    by_cases other : ∃ s, s<4 ∧ s≠r ∧ T s i ≠ U s i
    · obtain ⟨s,hs,ne,y⟩ := other
      have := double_loss (a:=0) hs hr ne y x
      have := double_loss (a:=1) hs hr ne y x
      omega
    · have good := single (U:=U) leaf old hr x
        (fun j l ne => Classical.byContradiction (fun n => other ⟨j,l,ne,n⟩))
      have := positive (a:=0) hr x
      have := positive (a:=1) hr x
      unfold credit
      cases e : T r 0 <;> rw [e] at good <;> rw [if_pos good] <;> omega
  · have h (t : Bool) : member T U last t i := by
      refine ⟨leaf,1,by decide,?_⟩
      intro j lj
      have keep : T j i = U j i := Classical.byContradiction (fun n => edit ⟨j,lj,n⟩)
      simp [twist,norm,keep]
    simp [credit,h]; omega

theorem sum_credits {T U : Table} {last : Nat} (old : Stage T 4 0 last) :
    4*(last-1) ≤ 2*(tally (member T U last false) (last+1) +
      tally (member T U last true) (last+1)) + totalFee T U (last+1) := by
  have whole (n : Nat) (l : n≤last+1) :
      4*(n-2) ≤ 2*(tally (member T U last false) n + tally (member T U last true) n) +
        totalFee T U n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases low : 2≤n
      · have prev := ih (by omega)
        have cur := local_credits (U:=U) (i:=n) ⟨low,by omega⟩ old
        unfold credit at cur
        rw [totalFee,if_pos low,tally,tally]
        omega
      · rw [show n+1-2=0 by omega]
        exact Nat.zero_le _
  have := whole (last+1) (by omega)
  omega

theorem price_bound {T U : Table} {last m : Nat} (lo : 2≤last)
    (old : Stage T 4 0 last) (new : Complete U (4+2*m) last) :
    4*(last-1) ≤ 4*bin (2*m) m + 8*bin (2*m) (m-1) + totalFee T U (last+1) := by
  have := sum_credits (U:=U) old
  have := fits true lo old new
  have := fits false lo old new
  omega

end
end Prism
