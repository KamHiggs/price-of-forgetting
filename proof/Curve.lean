import Completion

/-! Minimum recall curve for an arbitrary old four-row book, all positive
    even suffix lengths, and all sizes through balanced capacity. -/
namespace Upgrade
open Handoff Family Cube Classical
noncomputable section

def price (k m : Nat) :=
  max (2*(k-bin (2*m) m)) (4*k-4*bin (2*m) m-8*bin (2*m) (m-1))

theorem lower {T U : Table} {last m : Nat} (lo : 2≤last)
    (old : Stage T 4 0 last) (new : Complete U (4+2*m) last) :
    price (last-1) m ≤ totalFee T U (last+1) := by
  have a := Nat.le_trans (Nat.mul_le_mul_left 2 (min_touched lo old new))
    (fee_lower (last+1))
  have b := Prism.price_bound lo old new
  unfold price
  omega

theorem start {T : Table} {last m : Nat} (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) (room : deficit last m ≤ 4*bin (2*m) (m-1)) :
    ∃ U, Valid T U last m ∧ totalFee T U (last+1) ≤ price (last-1) m := by
  let p := spread (deficit last m) (bin (2*m) (m-1))
  obtain ⟨sel,fit⟩ := spread_info (last:=last) room
  have num : tally (chosen p last) (last+1) = deficit last m := by
    rw [spread_count _ (by omega)]
    unfold deficit; omega
  have kept : tally (fiber p last 4) (last+1) ≤ bin (2*m) m := by
    have t := total last lo (P:=fiber p last 4) (Q:=chosen p last) (by
      intro i
      by_cases l : Leaf last i
      · have bound : p i ≤ 4 := sel.2.2 i l.2
        simp [fiber,chosen,l]; omega
      · simp [fiber,chosen,l])
    unfold deficit at num
    omega
  have positions : ∃ tag, Tags last m p tag := by
    apply allocate_per_row sel
    · exact slots_of_count (fun i h => Nat.lt_succ_of_le h.1.2) kept
    · exact fun s hs => slots_of_count (fun i h => Nat.lt_succ_of_le h.1.2) (fit s hs)
  obtain ⟨tag,ok⟩ := positions
  let U := twist (build (norm T) p tag) (T 0)
  have plan : ExactEdits T U p := by
    intro i j l
    simp only [U,twist,build,if_pos l,change,norm]
    by_cases eq : j=p i <;> cases a : T j i <;> cases b : T 0 i <;> simp [eq]
  refine ⟨U,⟨full hm sel ok old lo,?_,?_⟩,?_⟩
  · intro i hi
    exact flip (build_balanced hm sel ok (normalized_stage old) i hi) (T 0 i)
  · intro i hi j lj
    have a : p i=4 := by
      rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i
      · exact sel.1
      · exact sel.2.1
    apply Classical.byContradiction
    intro x
    have := (plan _ _ lj).mp x
    omega
  · rw [exact_fee sel plan _ (by omega),num]
    unfold price deficit; omega

theorem upper {T : Table} {last m : Nat} (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) (room : last+1 ≤ bin (3+2*m) (m+1)) :
    ∃ U, Valid T U last m ∧ totalFee T U (last+1) ≤ price (last-1) m := by
  induction last with
  | zero => omega
  | succ n ih =>
    by_cases low : deficit (n+1) m ≤ 4*bin (2*m) (m-1)
    · exact start hm lo old low
    have bn : 1 ≤ bin (2*m) m := by have := Prism.mid_lt m (fun _ => false); omega
    unfold deficit at low
    have prev : Stage T 4 0 n :=
      ⟨old.1,fun i l u => old.2 i l (by omega)⟩
    obtain ⟨U,h,cost⟩ := ih (by omega) prev (by omega)
    obtain ⟨V,valid,budget,_⟩ := expand (by omega) h (by omega)
    refine ⟨V,valid,?_⟩
    change totalFee T V (n+1+1) ≤ totalFee T U (n+1) + 4 at budget
    unfold price at *
    omega

/-- For k = last − 1 leaves and N = 4+2m rows, if k+2 ≤ C(N−1,N/2−1),
    the optimum is max{0, 2(k−B), 4(k−B−2D)}. Charge one unit per old
    edge-row whose two-bit reading changes, even if both bits change. -/
theorem minimum_recall {T : Table} {last m : Nat} (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) (room : last+1 ≤ bin (3+2*m) (m+1)) :
    (∃ U, Complete U (4+2*m) last ∧ totalFee T U (last+1) = price (last-1) m) ∧
    (∀ V, Complete V (4+2*m) last → price (last-1) m ≤ totalFee T V (last+1)) := by
  obtain ⟨U,h,b⟩ := upper hm lo old room
  exact ⟨⟨U,h.1,Nat.le_antisymm b (lower lo old h.1)⟩,fun _ valid => lower lo old valid⟩

end
end Upgrade

namespace Upgrade
open Handoff Cube Family Classical

/-- For an even total number of rows, simple normalization followed by
    the odd-cube antichain bound already matches balanced capacity. -/
theorem necessary {U : Table} {last m : Nat} (new : Complete U (4+2*m) last) :
    last+1 ≤ bin (3+2*m) (m+1) := by
  let r := 3+2*m
  let f := fun i => Cube.color r (tail (norm U) 1 i)
  have bound (i) : f i < bin (3+2*m) (m+1) := by
    have h := color_lt r (tail (norm U) 1 i)
    rw [show r/2=m+1 by unfold r; omega] at h
    exact h
  have sep (a b) (l : a<b) (u : b≤last) : f a ≠ f b := by
    have both : Covers (norm U) (1+r) a b := by
      rw [show 1+r=4+2*m by unfold r; omega]
      exact norm_covers (new a b l u)
    have eq (i j) : Tied (norm U) 1 i j := by
      intro k h
      simp [norm,show k=0 by omega]
    obtain ⟨j,h,x,y⟩ := both false true
    exact Cube.distinct (after_lock (eq a b) (both true false))
      (after_lock (eq b a) ⟨j,h,y,x⟩)
  apply Classical.byContradiction
  intro bad
  exact pigeon _ f (fun i _ => bound i) (fun i j l u => sep i j l (by omega))

/-- A single statement combining feasibility, construction cost and
    a universal lower bound for all odd or even numbers of items. -/
theorem attainable {T : Table} {last m limit : Nat} (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) :
    (∃ U, Complete U (4+2*m) last ∧ totalFee T U (last+1) ≤ limit) ↔
      last+1 ≤ bin (3+2*m) (m+1) ∧ price (last-1) m ≤ limit := by
  constructor
  · rintro ⟨U,works,budget⟩
    exact ⟨necessary works,Nat.le_trans (lower lo old works) budget⟩
  · rintro ⟨room,budget⟩
    obtain ⟨U,works,cost⟩ := (minimum_recall hm lo old room).1
    exact ⟨U,works,Nat.le_trans (Nat.le_of_eq cost) budget⟩

end Upgrade
