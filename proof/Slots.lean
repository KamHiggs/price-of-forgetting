import Frontier

/-! For a target with the minimum possible number of touched leaves
    and one edit on each, exactly which assignments are feasible? -/
namespace Family
open Handoff Cube Classical
noncomputable section

def fiber (p : Nat → Nat) (last s i : Nat) := Leaf last i ∧ p i = s
def project (V : Table) (s i : Nat) : Word
  | 0 => V s i
  | j+1 => V (4+j) i

theorem outside_three {V : Table} {s r a b : Nat}
    (tie : ∀ j, j<4 → j ≠ s → V j a = V j b)
    (event : ∃ j, j<4+r ∧ V j a = true ∧ V j b = false) :
    ∃ k, k<r+1 ∧ project V s a k = true ∧ project V s b k = false := by
  obtain ⟨j,l,x,y⟩ := event
  by_cases e : j=s
  · subst j
    exact ⟨0,by omega,x,y⟩
  have h : 4 ≤ j := by
    apply Classical.byContradiction
    intro bad
    have := tie j (by omega) e
    simp [x,y] at this
  exact ⟨j-4+1,by omega,by simp [project,Nat.add_sub_of_le h,x],
    by simp [project,Nat.add_sub_of_le h,y]⟩

/-- Forget the three positions shared by all columns in these two groups.
    The projected columns still require both directions of disagreement. -/
theorem joint_bound {T U : Table} {last r s : Nat} {P : Nat → Prop}
    (lo : 2 ≤ last) (old : Stage T 4 0 last) (new : Complete U (4+r) last)
    (only : ∀ i, P i → Leaf last i ∧ ∀ j, j<4 → j ≠ s → T j i = U j i) :
    tally P (last+1) ≤ bin (r+1) ((r+1)/2) := by
  let V := twist U (T 0)
  have lock := (next_lock (initial T last) (normalized_stage old) lo (by omega)).2
  apply count_of_slots
  refine ⟨fun i => color (r+1) (project V s i),fun i _ => color_lt _ _,?_⟩
  have sep (a b : Nat) (ha : P a) (hb : P b) (lt : a<b) :
      color (r+1) (project V s a) ≠ color (r+1) (project V s b) := by
    obtain ⟨la,ka⟩ := only a ha
    obtain ⟨lb,kb⟩ := only b hb
    have tie (j) (l : j<4) (h : j ≠ s) : V j a = V j b := by
      unfold V twist
      rw [← ka j l h, ← kb j l h]
      exact lock a b la.1 la.2 lb.1 lb.2 j l
    have c := twist_covers (T 0) (new a b lt lb.2)
    obtain ⟨j,l,x,y⟩ := c false true
    exact distinct (outside_three tie (c true false))
      (outside_three (fun i u v => (tie i u v).symm) ⟨j,l,y,x⟩)
  intro i j a b e
  by_cases lt : i<j
  · exact False.elim (sep i j a b lt e)
  by_cases gt : j<i
  · exact False.elim (sep j i b a gt e.symm)
  omega

theorem add_counts {P Q : Nat → Prop} (disjoint : ∀ i, P i → Q i → False) (n : Nat) :
    tally (fun i => P i ∨ Q i) n = tally P n + tally Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := disjoint n
    simp only [tally,ih]
    by_cases x : P n <;> by_cases y : Q n <;> simp [x,y] at this ⊢ <;> omega

def ExactEdits (T U : Table) (p : Nat → Nat) :=
    ∀ i j, j < 4 → (T j i ≠ U j i ↔ j = p i)

/-- For any original book, fix a request leaving exactly B leaves
    untouched, with each other leaf edited once. This is feasible iff
    no old row is assigned more than D edits. -/
theorem exact_slots {T : Table} {last m : Nat} {p : Nat → Nat}
    (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last)
    (sel : Selection p last)
    (kept : tally (fiber p last 4) (last+1) = bin (2*m) m) :
    (∃ U, Complete U (4+2*m) last ∧ ExactEdits T U p) ↔
    (∀ s, s<4 → tally (fiber p last s) (last+1) ≤ bin (2*m) (m-1)) := by
  constructor
  · rintro ⟨U,new,edits⟩ s hs
    have h := joint_bound (s:=s) (P:=fun i => fiber p last 4 i ∨ fiber p last s i)
        lo old new (by
      intro i hi
      refine ⟨hi.elim And.left And.left,?_⟩
      intro j lj ne
      apply Classical.byContradiction
      intro bad
      have eq := (edits i j lj).mp bad
      rcases hi with x|y <;> unfold fiber at * <;> omega)
    rw [add_counts (P:=fiber p last 4) (Q:=fiber p last s)
          (fun i a b => by unfold fiber at a b; omega),kept,show (2*m+1)/2 = m by omega] at h
    have pascal : bin (2*m+1) m = bin (2*m) m + bin (2*m) (m-1) := by
      cases m with
      | zero => omega
      | succ n => rfl
    omega
  · intro fits
    apply realize_per_row hm lo old sel
    · exact slots_of_count (fun i h => Nat.lt_succ_of_le h.1.2) (Nat.le_of_eq kept)
    · exact fun s hs => slots_of_count (fun i h => Nat.lt_succ_of_le h.1.2) (fits s hs)
end
end Family
