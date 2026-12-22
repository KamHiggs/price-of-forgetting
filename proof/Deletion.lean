import Palette

namespace Deletion
open Handoff Family Cube Defense Palette

/-- Minimum number of ordinary vertices whose removal leaves a b-colorable graph. -/
def Minimum (E : Graph) (last b k : Nat) :=
  (∃ P, (∀ i, P i → Leaf last i) ∧ tally P (last+1) = k ∧ Colors (rest E P) last b) ∧
  (∀ P, (∀ i, P i → Leaf last i) → Colors (rest E P) last b → k ≤ tally P (last+1))

variable {T : Table} {last m k : Nat} {E : Graph}

theorem lower (lo : 2≤last) (old : Stage T 4 0 last)
    (minim : Minimum E last (bin (2*m) m) k)
    (U) (valid : Meets (grow E) last (4+2*m) U) :
    2*k ≤ totalFee T U (last+1) ∧ k ≤ Readings.cells T U (last+1) := by
  have := minim.2 _ (fun i p => p.1) (forced lo old valid)
  have := fee_lower (T:=T) (U:=U) (last:=last) (last+1)
  have := cell_count T U last (last+1)
  omega

theorem exact_small (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last)
    (minim : Minimum E last (bin (2*m) m) k) (small : k≤4*bin (2*m) (m-1)) :
    Exact E T last m k := by
  have force := lower lo old minim
  obtain ⟨P,a,b,c⟩ := minim.1
  obtain ⟨U,v,p,q⟩ := (budget_iff (E:=E) (fee:=2*k) (keys:=k) (by omega) hm lo old small).2
    ⟨P,a,Nat.le_of_eq b,c⟩
  have := force U v
  exact ⟨⟨U,v,by omega,by omega⟩,force⟩

/-- A triangle-free target where even rational clique weights miss the price. -/
def cycle : Graph := fun i j => j=i+1 ∨ (i=2 ∧ j=6)

theorem five_cycle {S} (old : Stage S 4 0 6) : Exact cycle S 6 1 1 := by
  apply exact_small (by decide) (by decide) old _ (by decide)
  change Minimum cycle 6 2 1
  constructor
  · refine ⟨(fun i => i=2),fun _ x => by unfold Leaf; omega,?_,
      fun i => i%2,fun i _ => Nat.mod_lt i (by decide),?_⟩
    · simp [tally]
    rintro i j l u ⟨_,e,a,_⟩
    unfold cycle at e
    dsimp at a ⊢
    omega
  rintro P _ ⟨f,b,c⟩
  by_cases some : ∃ i, i<7 ∧ P i
  · obtain ⟨i,x,y⟩ := some
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (tally_lt P i 7 x y)
  have no (i) (l : i≤6) : ¬P i := fun p => some ⟨i,by omega,p⟩
  have edge (i j : Nat) (s : 2≤i) (u : j≤6) (e : j=i+1 ∨ (i=2 ∧ j=6)) : f i ≠ f j :=
    c _ _ (by omega) u ⟨s,e,no i (by omega),no j u⟩
  have := b 2 (by decide)
  have := b 3 (by decide)
  have := b 4 (by decide)
  have := b 5 (by decide)
  have := b 6 (by decide)
  have := edge 2 3 (by decide) (by decide) (by decide)
  have := edge 3 4 (by decide) (by decide) (by decide)
  have := edge 4 5 (by decide) (by decide) (by decide)
  have := edge 5 6 (by decide) (by decide) (by decide)
  have := edge 2 6 (by decide) (by decide) (by decide)
  omega

theorem no_triangle {i j k : Nat} (s : i<j) (t : j<k)
    (x : cycle i j) (y : cycle j k) : ¬ cycle i k := by
  unfold cycle at *
  omega

end Deletion
