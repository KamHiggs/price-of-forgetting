import Packing

/-! An upper certificate for the same two objectives. -/
namespace Palette
open Handoff Family Cube Classical Defense Packing Upgrade

/-- Algebraic cost increments. Use m > 0 for a realizable palette. -/
def toll (m j : Nat) :=
  if j < bin (2*m) m then 0 else if j < bin (2*m) m + 4*bin (2*m) (m-1) then 1 else 2

variable {T U : Table} {last q m : Nat} {E : Graph}

theorem firstRows (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) (room : deficit last m ≤ 4*bin (2*m) (m-1)) :
    ∃ V, Upgrade.Valid T V last m ∧ ∀ i, Leaf last i → edits T V i ≤ toll m (i-2) := by
  let b := bin (2*m) m
  let w := bin (2*m) (m-1)
  let p := fun i => spread (4*w) w (i-b)
  have sp := spread_info (last:=last) (d:=4*w) (w:=w) (by omega)
  have idle (i) (l : i < b+2) : p i = 4 := by
    unfold p spread
    rw [if_pos (Or.inl (by omega))]
  have sel : Selection p last :=
    ⟨idle 0 (by omega),idle 1 (by omega),fun i h => sp.1.2.2 (i-b) (by omega)⟩
  have mid : Fits (fun i => Leaf last i ∧ p i = 4) b := by
    refine ⟨fun i => i-2,?_,?_⟩
    · intro i h
      unfold deficit at room
      change last-1-b ≤ 4*w at room
      unfold p spread Leaf at h
      dsimp
      repeat' first | omega | split at h
    intro i j hi hj eq
    unfold Leaf at hi hj
    dsimp at eq
    omega
  have low (s) (hs : s<4) : Fits (fun i => Leaf last i ∧ p i = s) w := by
    obtain ⟨f,hf,inj⟩ := slots_of_count (fun _ x => Nat.lt_succ_of_le x.1.2) (sp.2 s hs)
    have ok (i) (h : Leaf last i ∧ p i = s) : fiber (spread (4*w) w) last s (i-b) := by
      have l : 2≤i-b := by
        apply Classical.byContradiction
        intro bad
        have := idle i (by omega)
        omega
      exact ⟨⟨l,by have := h.1.2; omega⟩,h.2⟩
    refine ⟨fun i => f (i-b),fun i h => hf _ (ok i h),?_⟩
    intro i j a c eq
    have x := ok i a
    have y := ok j c
    have := inj _ _ x y eq
    have := x.1.1
    have := y.1.1
    omega
  obtain ⟨tag,ok⟩ := allocate_per_row (m:=m) sel mid low
  let U := twist (build (norm T) p tag) (T 0)
  have plan : ExactEdits T U p := by
    intro i j l
    simp only [U,twist,build,if_pos l,change,norm]
    by_cases eq : j=p i <;> cases a : T j i <;> cases b : T 0 i <;> simp [eq]
  refine ⟨U,⟨full hm sel ok old lo,?_,?_⟩,?_⟩
  · intro i hi
    exact flip (build_balanced hm sel ok (normalized_stage old) i hi) (T 0 i)
  · intro i hi j lj
    apply Classical.byContradiction
    intro x
    have := (plan i j lj).mp x
    have := idle i (by omega)
    omega
  intro i h
  unfold edits toll
  rw [count_one _ _ _ (plan i)]
  by_cases l : i-2 < bin (2*m) m
  · rw [idle i (by unfold b; omega),if_pos l]; decide
  rw [if_neg l]
  split <;> split <;> omega

/-- One ordered palette simultaneously realizes all three edit ceilings. -/
theorem palette (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last)
    (room : last+1 ≤ bin (3+2*m) (m+1)) :
    ∃ V, Upgrade.Valid T V last m ∧ ∀ i, Leaf last i → edits T V i ≤ toll m (i-2) := by
  induction last with
  | zero => omega
  | succ n ih =>
    by_cases low : deficit (n+1) m ≤ 4*bin (2*m) (m-1)
    · exact firstRows hm lo old low
    have bn : 1 ≤ bin (2*m) m := by have := Prism.mid_lt m (fun _ => false); omega
    unfold deficit at low
    have prev : Stage T 4 0 n := ⟨old.1,fun i l u => old.2 i l (by omega)⟩
    obtain ⟨U,h,cost⟩ := ih (by omega) prev (by omega)
    obtain ⟨V,valid,budget,same⟩ := expand (by omega) h (by omega)
    refine ⟨V,valid,?_⟩
    intro i l
    by_cases e : i≤n
    · have : edits T V i = edits T U i := by simp [edits,same i e]
      rw [this]
      exact cost i ⟨l.1,e⟩
    have : i=n+1 := by have := l.2; omega
    subst i
    have eq := equal_fee (T:=T) (V:=V) (U:=U) (n+1) (by omega) (fun a b => same a (by omega))
    rw [Readings.two_per_cell T V _ valid.2.2] at budget eq
    rw [Readings.cells] at budget
    unfold edits toll
    split <;> first | omega | split <;> omega

def Proper (E : Graph) (last q : Nat) (f : Nat → Nat) :=
  (∀ i, 2≤i → i≤last → f i < q) ∧
  ∀ i j, 2≤i → i<j → j≤last → E i j → f i ≠ f j

def bill (f : Nat → Nat) (last m : Nat) :=
  sum (fun i => if 2≤i then toll m (f i) else 0) (last+1)

theorem coloring {f : Nat → Nat} (lo : 2≤last) (old : Stage T 4 0 last)
    (hm : 0<m) (cap : q+2≤bin (3+2*m) (m+1)) (c : Proper E last q f) :
    ∃ U, Meets (grow E) last (4+2*m) U ∧ totalFee T U (last+1) ≤ 2*bill f last m ∧
      Readings.cells T U (last+1) ≤ bill f last m := by
  let S : Table := fun s i => norm T s (min i 2)
  have st := normalized_stage old
  have base : Stage S 4 0 (q+1) := by
    refine ⟨st.1,?_⟩
    intro i l _
    have h := st.2 2 (by decide) lo
    simpa only [S,Covers,show min i 2 = 2 by omega,show min 0 2 = 0 by decide,
      show min (0+1) 2 = 1 by decide] using h
  have b := c.1 2 (by decide) lo
  obtain ⟨V,valid,cost⟩ := palette hm (by omega) base cap
  let a := fun i => if i<2 then i else 2+f i
  have bound (i) (u : i≤last) : a i ≤ q+1 := by
    unfold a
    split
    · omega
    have := c.1 i (by omega) u
    omega
  have separate (i j) (l : i<j) (u : j≤last) (e : grow E i j) : a i ≠ a j := by
    by_cases h : i<2
    · simp only [a,if_pos h]; split <;> omega
    have := c.2 i j (by omega) l u (Or.resolve_left e h)
    simp only [a,if_neg h,if_neg (show ¬j<2 by omega)]
    omega
  let U := twist (fun s i => V s (a i)) (T 0)
  have ok : Meets (grow E) last (4+2*m) U := by
    intro i j l u e
    apply twist_covers
    rcases Nat.lt_or_gt_of_ne (separate i j l u e) with x|x
    · exact valid.1 _ _ x (bound j u)
    intro v w
    obtain ⟨s,hs,hj,hi⟩ := valid.1 _ _ x (bound i (by omega)) w v
    exact ⟨s,hs,hi,hj⟩
  have lock := (next_lock (initial T last) st lo (by omega)).2
  have same (i s) (v : i≤last) (l : s<4) : S s (a i) = norm T s i := by
    by_cases h : i<2
    · simp [S,a,h,show min i 2 = i by omega]
    have aux : min (a i) 2 = 2 := by unfold a; rw [if_neg h]; omega
    unfold S
    rw [aux]
    exact lock 2 i (by decide) lo (by omega) v s l
  have agree (i) (l : i<2) (s) (x : s<4) : T s i = U s i := by
    have y : a i < 2 := by simp [a,l]
    simp only [U,twist]
    rw [← valid.2.2 _ y _ x,same i s (by omega) x]
    simp [norm]
  have amt : Readings.cells T U (last+1) ≤ bill f last m := by
    rw [← all_cells]
    apply Packing.mono
    intro i v
    by_cases l : 2≤i
    · have eq (n) (x : n≤4) : tally (fun s => T s i ≠ U s i) n =
          tally (fun s => S s (a i) ≠ V s (a i)) n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [tally,tally,ih (by omega)]
          have z : T n i ≠ U n i ↔ S n (a i) ≠ V n (a i) := by
            rw [same _ _ (by omega) (by omega)]
            simp only [norm,U,twist]
            cases T n i <;> cases T 0 i <;> cases V n (a i) <;> decide
          simp [z]
      rw [if_pos l,edits,eq _ (by omega)]
      have y : 2≤a i := by simp [a,Nat.not_lt.mpr l]
      have t := cost (a i) ⟨y,bound i (by omega)⟩
      rw [show a i - 2 = f i by simp [a,Nat.not_lt.mpr l]] at t
      exact t
    rw [if_neg l,edits,Readings.zero_count _ _ (fun r x => not_not_intro (agree _ (by omega) r x))]
    exact Nat.le_refl _
  exact ⟨U,ok,by rw [Readings.two_per_cell T U _ agree]; omega,amt⟩

/-- The same witness attains both minima. Competitors may change the anchors. -/
def Exact (E : Graph) (T : Table) (last m k : Nat) :=
  (∃ U, Meets (grow E) last (4+2*m) U ∧ totalFee T U (last+1) = 2*k ∧
    Readings.cells T U (last+1) = k) ∧
  (∀ U, Meets (grow E) last (4+2*m) U →
    2*k ≤ totalFee T U (last+1) ∧ k ≤ Readings.cells T U (last+1))

theorem sandwich {g : Groups} {f : Nat → Nat} {h r k : Nat} (lo : 2≤last)
    (old : Stage T 4 0 last) (hm : 0<m) (cap : q+2≤bin (3+2*m) (m+1))
    (c : Proper E last q f) (pack : Pack E last g h r) (pos : 0<r)
    (upper : bill f last m ≤ k) (lower : r*(2*k) ≤ quotePack g h (last+1) m) :
    Exact E T last m k := by
  have force (U) (new : Meets (grow E) last (4+2*m) U) :
      2*k ≤ totalFee T U (last+1) ∧ k ≤ Readings.cells T U (last+1) := by
    have p := packing lo old pack new
    have z := Nat.le_trans lower p.2
    rw [Nat.mul_left_comm] at z
    exact ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans lower p.1) pos,
      Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left z (by decide)) pos⟩
  obtain ⟨V,x,y,z⟩ := coloring lo old hm cap c
  have := force V x
  exact ⟨⟨V,x,by omega,by omega⟩,force⟩

end Palette
