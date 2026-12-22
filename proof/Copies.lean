import Regular

/-! Blow up each job of the regular examples into n independent jobs.
The palette is reused. Each row clique has n disjoint copies. -/
namespace Copies
open Handoff Family Cube Defense Packing Palette Layers Parts Pairs Regular

def base (i : Nat) := 2+(i-2)%20
def block (i : Nat) := (i-2)/20

/-- The finite graph is read at i < j. Use the symmetric masks of Regular. -/
def expand (v : List Nat) : Graph := fun i j => target v (base i) (base j)
def colorAt (f : Nat → Nat) (i : Nat) := f (base i)
def levelAt (f : Nat → Nat) (i : Nat) := 22*block i + rank f (base i)

theorem rows {v f} (metric : Metric v) (check : Pairs.Check f 21 7)
    (ok : Agree v f) (n : Nat) :
    Aligned (expand v) (20*n+1) 7 (22*n) (colorAt f) (levelAt f) := by
  have d := ordered check
  have a := adapt check ok
  have range (i) : 2 ≤ base i ∧ base i ≤ 21 := by unfold base; omega
  have bound (i) := a.2.2 (base i) (range i).1 (range i).2
  refine ⟨⟨fun i _ _ => d.1 _ (range i).1 (range i).2,?_⟩,?_,?_⟩
  · intro i j _ _ _ e
    have bi := range i
    have bj := range j
    unfold expand at e
    unfold colorAt
    rcases Nat.lt_trichotomy (base i) (base j) with x|x|x
    · exact a.1.2 _ _ bi.1 x bj.2 e
    · rw [x] at e
      have z := (metric.1 ⟨base j-2,by omega⟩).1
      change bit v (base j-2) (base j-2) = false at z
      exact False.elim (Bool.false_ne_true (z.symm.trans e))
    have z := metric.2.1 ⟨base i-2,by omega⟩ ⟨base j-2,by omega⟩
    exact Ne.symm (a.1.2 _ _ bj.1 x bi.2 (z.symm.trans e))
  · intro i j u x _ eq
    have si := (bound i).1
    have sj := (bound j).1
    unfold levelAt at eq
    have b : block i = block j := by omega
    have lt : base i < base j := by unfold block at b; unfold base; omega
    exact a.2.1 _ _ (range i).1 lt (range j).2 (by omega)
  intro i u x
  have si := (bound i).1
  have bi := range i
  have bn : block i < n := by unfold block; omega
  constructor
  · unfold levelAt; omega
  apply enough (colorAt f) (levelAt f) (20*n+2) (levelAt f i) (colorAt f i+1)
  intro k hk
  have high := higher f bi.1 (show base i < 22 by omega)
  obtain ⟨j,y,z,c,r⟩ := hit f (Nat.lt_of_lt_of_le high
    (d.2 k (f (base i)) (by unfold colorAt at hk; omega) (d.1 _ bi.1 bi.2)))
  let p := 20*block i+j
  have e : base p = j := by unfold base p; omega
  have t : block p = block i := by unfold p block; omega
  exact ⟨p,by unfold p; omega,by unfold p; omega,
    by unfold colorAt; rw [e,c],by unfold levelAt; rw [e,r,t]⟩

theorem translate (g : Nat → Nat) (n k : Nat) :
    sum g (n+k) = sum g n + sum (fun j => g (n+j)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc n k 1,sum,ih,sum,Nat.add_assoc]

theorem cost (f : Nat → Nat) (n m : Nat) :
    bill (colorAt f) (20*n+1) m = n*bill f 21 m := by
  let g := fun i => if 2≤i then toll m (colorAt f i) else 0
  let u := fun i => if 2≤i then toll m (f i) else 0
  change sum g (20*n+2) = n * sum u (2+20)
  induction n with
  | zero => simp [g,sum]
  | succ n ih =>
    rw [show 20*(n+1)+2=20*n+2+20 by omega,translate g,ih,Nat.succ_mul n]
    apply congrArg (n * sum u (2+20) + ·)
    rw [translate u,show sum u 2 = 0 by rfl,Nat.zero_add]
    have eq (i) (l : i≤20) :
        sum (fun j => g (20*n+2+j)) i = sum (fun j => u (2+j)) i := by
      induction i with
      | zero => rfl
      | succ i h =>
        rw [sum,sum,h (by omega)]
        simp only [g,u,colorAt,if_pos (show 2≤20*n+2+i by omega),if_pos (show 2≤2+i by omega),
          show base (20*n+2+i) = 2+i by unfold base; omega]
    exact eq _ (by decide)

theorem across {T n m x y} (pos : 0<n) (old : Stage T 4 0 (20*n+1))
    (hm : 0<m) (cap : 7+2≤bin (3+2*m) (m+1)) (xa : bill a 21 m = x) (yb : bill b 21 m = y) :
    Exact (expand left) T (20*n+1) m (n*x) ∧ Exact (expand right) T (20*n+1) m (n*y) := by
  have ca : Pairs.Check a 21 7 := by unfold Pairs.Check; decide +kernel
  have cb : Pairs.Check b 21 7 := by unfold Pairs.Check; decide +kernel
  have va : Agree left a := by unfold Agree; decide +kernel
  have vb : Agree right b := by unfold Agree; decide +kernel
  rw [← xa,← yb,← cost,← cost]
  exact ⟨aligned (by omega) old hm cap (rows metrics.1 ca va n),
         aligned (by omega) old hm cap (rows metrics.2 cb vb n)⟩

/-- Six codes, including a second price tier. -/
theorem family {T n} (pos : 0<n) (old : Stage T 4 0 (20*n+1)) :
    Exact (expand left) T (20*n+1) 1 (n*14) ∧ Exact (expand right) T (20*n+1) 1 (n*13) :=
  across pos old (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- With all eight three-bit codes usable, the minimum doubles on the left. -/
theorem three_bits {T n} (pos : 0<n) (old : Stage T 4 0 (20*n+1)) :
    Exact (expand left) T (20*n+1) 2 (n*2) ∧ Exact (expand right) T (20*n+1) 2 (n*1) :=
  across pos old (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- Two additional codes already erase both costs in this example. -/
theorem ten_codes {T n} (pos : 0<n) (old : Stage T 4 0 (20*n+1)) :
    Exact (expand left) T (20*n+1) 3 0 ∧ Exact (expand right) T (20*n+1) 3 0 := by
  simpa using across (x:=0) (y:=0) (m:=3) pos old (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Copies
