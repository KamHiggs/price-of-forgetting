import Palette

/-!
Optimality from local checks. Partition the ordinary jobs into cliques.
On every clique of size s, a proper coloring must use only colors below s.
No numerical budget equality is assumed.
-/
namespace Layers
open Handoff Family Cube Defense Packing Palette
variable {T : Table} {last m q h : Nat} {E : Graph}

def row (level : Nat → Nat) : Groups := fun t i => level i == t

def Aligned (E : Graph) (last q h : Nat) (f level : Nat → Nat) :=
  Proper E last q f ∧
  (∀ i j, 2≤i → i<j → j≤last → level i = level j → E i j) ∧
  ∀ i, 2≤i → i≤last → level i < h ∧ f i < count (row level) (level i) (last+1)

/-- The price curve is the integral of the three consecutive tolls. -/
theorem marginal (m n) :
    Upgrade.price n m = 2 * sum (toll m) n := by
  induction n with
  | zero => simp [Upgrade.price,sum]
  | succ n ih =>
    rw [sum]
    unfold Upgrade.price at *
    rw [toll]
    split <;> first | omega | split <;> omega

theorem atMostOne (p : Nat → Prop) [DecidablePred p] (n)
    (unique : ∀ i j, i<j → j<n → p i → p j → False) :
    sum (fun i => if p i then 1 else 0) n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sum]
    by_cases last : p k
    · have out (a) (ha : a≤k) : sum (fun i => if p i then 1 else 0) a = 0 := by
        induction a with
        | zero => rfl
        | succ a ia =>
          rw [sum,ia (by omega),if_neg (fun x => unique a k (by omega) (by omega) x last)]
      rw [out k (by omega),if_pos last]; decide
    rw [if_neg last]
    exact ih (fun i j x y => unique i j x (by omega))

theorem rowBill {f l : Nat → Nat} (a : Aligned E last q h f l) (t : Nat) :
    sum (fun i => toll m (f i) * incidence (row l) t i) (last+1) ≤
      sum (toll m) (count (row l) t (last+1)) := by
  let n := count (row l) t (last+1)
  let p := fun j i => (2≤i ∧ l i=t) ∧ f i=j
  let F := fun j i => toll m j * (if p j i then 1 else 0)
  have cheap (j) (_ : j<n) : sum (F j) (last+1) ≤ toll m j := by
    have unique (i k) (x : i<k) (y : k<last+1) (u : p j i) (v : p j k) : False := by
      have e := a.2.1 i k u.1.1 x (by omega) (u.1.2.trans v.1.2.symm)
      exact a.1.2 i k u.1.1 x (by omega) e (u.2.trans v.2.symm)
    unfold F
    rw [scale]
    simpa using Nat.mul_le_mul_left (toll m j) (atMostOne (p j) (last+1) unique)
  have z := Packing.mono cheap
  rw [swap] at z
  refine Nat.le_trans (Packing.mono ?_) z
  intro i hi
  by_cases b : 2≤i ∧ l i=t
  · have lim := (a.2.2 i b.1 (by omega)).2
    rw [b.2] at lim
    have pick (k) (hk : f i<k) : toll m (f i) ≤ sum (fun j => F j i) k := by
      induction k with
      | zero => omega
      | succ k ih =>
        rw [sum]
        by_cases x : f i=k
        · simp [F,p,b,x]
        have := ih (by omega)
        omega
    simpa [incidence,row,b] using pick n lim
  simp [incidence,row,b]

theorem frequencies (l : Nat → Nat) (i n : Nat) :
    sum (fun t => incidence (row l) t i) n = if 2≤i ∧ l i<n then 1 else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih]
    simp only [incidence,row,beq_iff_eq]
    split <;> split <;> split <;> omega

/-- Any aligned rows and colors prove the exact price, even if edges
    between different rows are sparse. -/
theorem aligned {f l : Nat → Nat} (lo : 2≤last) (old : Stage T 4 0 last)
    (hm : 0<m) (cap : q+2≤bin (3+2*m) (m+1)) (a : Aligned E last q h f l) :
    Exact E T last m (bill f last m) := by
  have pack : Pack E last (row l) h 1 := by
    constructor
    · intro t _ i j b x u s v
      simp only [row,beq_iff_eq] at s v
      exact a.2.1 _ _ b x u (s.trans v.symm)
    intro i _
    rw [frequencies]
    split <;> decide
  apply sandwich lo old hm cap a.1 pack (by decide) (Nat.le_refl _)
  unfold quotePack
  simp only [marginal,scale,Nat.one_mul]
  apply Nat.mul_le_mul_left
  have z := Packing.mono (n:=h) (fun t _ => rowBill (m:=m) a t)
  rw [swap] at z
  refine Nat.le_trans (Packing.mono ?_) z
  intro i hi
  rw [scale,frequencies]
  by_cases u : 2≤i
  · simp [u,(a.2.2 i u (by omega)).1]
  simp [u]

end Layers
