import Family

/-! Cardinality and domination in the entire proved band. -/
namespace Family
open Handoff
open Cube
open Classical

noncomputable section

def tally (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => tally P n + (if P n then 1 else 0)

theorem tally_mono (P : Nat → Prop) (i n : Nat) (l : i≤n) : tally P i ≤ tally P n := by
  induction n with
  | zero => simp [show i=0 by omega]
  | succ n ih =>
    by_cases e : i=n+1
    · simp [e]
    have := ih (by omega)
    simp only [tally]
    omega

theorem tally_lt (P : Nat → Prop) (i n : Nat) (l : i<n) (h : P i) :
    tally P i < tally P n := by
  have t := tally_mono P (i+1) n (by omega)
  rw [tally,if_pos h] at t
  omega

theorem slots_of_count {P : Nat → Prop} {n b : Nat}
    (bounds : ∀ i, P i → i<n) (num : tally P n ≤ b) : Fits P b := by
  refine ⟨tally P,fun i h => Nat.lt_of_lt_of_le (tally_lt P i n (bounds i h) h) num,?_⟩
  intro i j hi hj e
  by_cases l : i<j
  · have := tally_lt P i j l hi
    omega
  by_cases r : j<i
  · have := tally_lt P j i r hj
    omega
  omega

theorem locate (P : Nat → Prop) (n k : Nat) (l : k<tally P n) :
    ∃ i, P i ∧ tally P i = k := by
  induction n with
  | zero => simp [tally] at l
  | succ n ih =>
    rw [tally] at l
    by_cases h : k < tally P n
    · exact ih h
    split at l
    · exact ⟨n,by assumption,by omega⟩
    · omega

theorem count_of_slots {P : Nat → Prop} {b : Nat} (n : Nat) (fit : Fits P b) :
    tally P n ≤ b := by
  obtain ⟨f,lt,inj⟩ := fit
  apply Classical.byContradiction
  intro bad
  have pick (k : Nat) : ∃ i, k ≤ b → P i ∧ tally P i = k := by
    by_cases h : k ≤ b
    · obtain ⟨i,l,q⟩ := locate P n k (by omega)
      exact ⟨i,fun _ => ⟨l,q⟩⟩
    exact ⟨0,fun l => (h l).elim⟩
  let g := fun k => choose (pick k)
  have spec (k) (h : k≤b) : P (g k) ∧ tally P (g k) = k := choose_spec (pick k) h
  apply pigeon b (fun i => f (g i)) (fun i h => lt _ (spec i h).1)
  intro i j l h eq
  have xi := spec i (by omega)
  have xj := spec j h
  have e := inj _ _ xi.1 xj.1 eq
  have k := xi.2
  rw [e,xj.2] at k
  omega

def cut (P : Nat → Prop) (d i : Nat) := P i ∧ tally P i < d

theorem cut_count (P : Nat → Prop) (d n : Nat) :
    tally (cut P d) n = min d (tally P n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,ih]
    unfold cut
    by_cases a : P n <;> by_cases b : tally P n < d <;> simp [a,b] <;> omega

theorem total (last : Nat) (lo : 2 ≤ last) {P Q : Nat → Prop}
    (partition : ∀ i, (P i ∨ Q i ↔ Leaf last i) ∧ ¬(P i ∧ Q i)) :
    tally P (last+1) + tally Q (last+1) = last-1 := by
  have all (n : Nat) (h : n ≤ last+1) : tally P n + tally Q n = n-2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have old := ih (by omega)
      have a := partition n
      unfold Leaf at a
      simp only [tally]
      by_cases x : P n <;> by_cases y : Q n <;> simp [x,y] at a ⊢ <;> omega
  exact (all _ (by omega)).trans (by omega)

def touched (T U : Table) (last i : Nat) :=
  Leaf last i ∧ ∃ j, j < 4 ∧ T j i ≠ U j i

theorem split_leaves {T U : Table} {last : Nat} (lo : 2≤last) :
    tally (fun i => Leaf last i ∧ ∀ j, j < 4 → T j i = U j i) (last+1) +
    tally (touched T U last) (last+1) = last-1 := by
  let P := fun i => Leaf last i ∧ ∀ j, j < 4 → T j i = U j i
  have sum := total last lo (P:=P) (Q:=touched T U last) (by
    intro i
    simp only [P,touched]
    constructor
    · constructor
      · rintro (h|h) <;> exact h.1
      · intro l
        by_cases same : ∀ j, j < 4 → T j i = U j i
        · exact Or.inl ⟨l,same⟩
        · simp at same
          exact Or.inr ⟨l,same⟩
    · rintro ⟨⟨_,h⟩,_,j,r,ne⟩
      exact ne (h j r))
  exact sum

theorem min_touched {T U : Table} {last m : Nat} (lo : 2 ≤ last)
    (old : Stage T 4 0 last) (new : Complete U (4+2*m) last) :
    last-1 - bin (2*m) m ≤ tally (touched T U last) (last+1) := by
  let P := fun i => Leaf last i ∧ ∀ j, j < 4 → T j i = U j i
  have fit : Fits P (bin (2*m) m) := by
    have cap := capacity lo old new
    rw [show 2*m/2=m by omega] at cap
    exact cap
  have sum := split_leaves (T:=T) (U:=U) lo
  change tally P (last+1) + _ = _ at sum
  have := count_of_slots (last+1) fit
  omega

def chosen (p : Nat → Nat) (last i : Nat) := Leaf last i ∧ p i < 4
def deficit (last m : Nat) := last - 1 - bin (2*m) m

/-- Any choice of the required number of different leaves, each at any
    chosen old row, admits an exact completion with just those edits. -/
theorem any_selection {T : Table} {last m : Nat} {p : Nat → Nat}
    (hm : 0 < m) (lo : 2 ≤ last) (old : Stage T 4 0 last) (sel : Selection p last)
    (band : deficit last m ≤ bin (2*m) (m-1))
    (num : tally (chosen p last) (last+1) = deficit last m) :
    ∃ U, Complete U (4+2*m) last ∧
      ∀ i j, j < 4 → (T j i ≠ U j i ↔ j = p i) := by
  have card := total last lo (P:=fun i => Leaf last i ∧ p i = 4)
      (Q:=chosen p last) (by
    intro i
    by_cases h : Leaf last i
    · have := sel.2.2 i h.2
      simp [chosen,h]
      omega
    · simp [chosen,h])
  apply realize_edits hm lo old sel
  · apply slots_of_count (n:=last+1) (fun i h => Nat.lt_succ_of_le h.1.2)
    unfold deficit at num
    omega
  · exact slots_of_count (n:=last+1) (fun i h => Nat.lt_succ_of_le h.1.2)
      (Nat.le_trans (Nat.le_of_eq num) band)

/-- Every arbitrary successful upgrade has a targeted repair whose damaged
    old cells are a subset, independent of inventory costs or orientation.
    In particular it recalls a subset of old pair/status types. -/
theorem domination {T U : Table} {last m : Nat}
    (hm : 0 < m) (lo : 2 ≤ last) (old : Stage T 4 0 last)
    (band : deficit last m ≤ bin (2*m) (m-1))
    (new : Complete U (4+2*m) last) :
    ∃ p V, Selection p last ∧ tally (chosen p last) (last+1) = deficit last m ∧
      Complete V (4+2*m) last ∧
      (∀ i j, j < 4 → (T j i ≠ V j i ↔ j = p i)) ∧
      (∀ a b r, r < 4 → affected T V a b r → affected T U a b r) := by
  let use := cut (touched T U last) (deficit last m)
  have useInfo (i : Nat) : use i → Leaf last i ∧ ∃ j, j<4 ∧ T j i ≠ U j i :=
    fun h => h.1
  let p := fun i => if h : use i then choose ((useInfo i h).2) else 4
  have info (i) : (use i ∧ p i < 4 ∧ T (p i) i ≠ U (p i) i) ∨ (¬use i ∧ p i = 4) := by
    by_cases h : use i
    · left
      exact ⟨h,by simpa [p,h] using choose_spec ((useInfo i h).2)⟩
    · exact Or.inr ⟨h,by simp [p,h]⟩
  have sel : Selection p last := by
    have e (i) (h : i < 2) : p i = 4 := by
      rcases info i with a|b
      · have l := (useInfo i a.1).1.1
        omega
      exact b.2
    exact ⟨e 0 (by omega),e 1 (by omega),fun i _ => by have := info i; omega⟩
  have num : tally (chosen p last) (last+1) = deficit last m := by
    have same : chosen p last = use := by
      funext i
      apply propext
      rcases info i with a|b
      · exact ⟨fun _ => a.1,fun h => ⟨(useInfo i h).1,a.2.1⟩⟩
      · simp [chosen,b.2,b.1]
    rw [same]
    exact (cut_count _ _ _).trans (Nat.min_eq_left (min_touched lo old new))
  obtain ⟨V,feasible,cells⟩ := any_selection hm lo old sel band num
  have hit (i j) (h : j < 4) (e : T j i ≠ V j i) : T j i ≠ U j i := by
    have t := (cells i j h).mp e
    rcases info i with a|b
    · rw [t]; exact a.2.2
    · omega
  exact ⟨p,V,sel,num,feasible,cells,fun a b r l x => Or.imp (hit a r l) (hit b r l) x⟩

end
end Family
