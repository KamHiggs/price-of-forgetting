import Layers

/-! Exact cost of every complete multipartite target within palette capacity.
Part names start at 0 and are ordered by nonincreasing population. -/
namespace Parts
open Handoff Family Cube Defense Packing Palette Layers
variable {T : Table} {last m q : Nat} {f : Nat → Nat}

def graph (f : Nat → Nat) : Graph := fun i j => f i ≠ f j
def pop (f : Nat → Nat) (j n : Nat) := count (row f) j n
def rank (f : Nat → Nat) (i : Nat) := pop f (f i) i
def Desc (f : Nat → Nat) (last q : Nat) :=
  (∀ i, 2≤i → i≤last → f i<q) ∧
  ∀ j k, j≤k → k<q → pop f k (last+1) ≤ pop f j (last+1)

theorem occ (f : Nat → Nat) (j i : Nat) :
    pop f j (i+1) = pop f j i + if 2≤i ∧ f i=j then 1 else 0 := by
  simp only [pop,count,sum,incidence,row,beq_iff_eq]

theorem higher (l : Nat → Nat) {i n : Nat} (x : 2≤i) (y : i<n) :
    rank l i < pop l (l i) n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [occ]
    by_cases z : i=k
    · subst k; simp [x,rank]
    have := ih (by omega)
    omega

theorem hit (f : Nat → Nat) {j n t : Nat} (x : t < pop f j n) :
    ∃ i, 2≤i ∧ i<n ∧ f i=j ∧ rank f i=t := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ x)
  | succ k ih =>
    by_cases z : t < pop f j k
    · obtain ⟨i,a,b,c,d⟩ := ih z
      exact ⟨i,a,by omega,c,d⟩
    rw [occ] at x
    split at x
    · rename_i u
      refine ⟨k,u.1,by omega,u.2,?_⟩
      unfold rank
      rw [u.2]
      omega
    omega

theorem enough (f l : Nat → Nat) (n t j : Nat)
    (all : ∀ k, k<j → ∃ i, 2≤i ∧ i<n ∧ f i=k ∧ l i=t) :
    j ≤ count (row l) t n := by
  let y := fun k i => if (2≤i ∧ l i=t) ∧ f i=k then 1 else 0
  have low (k) (a : k<j) : 1 ≤ sum (y k) n := by
    obtain ⟨i,b,c,d,e⟩ := all k a
    suffices ∀ m, i<m → 1 ≤ sum (y k) m from this _ c
    intro m h
    induction m with
    | zero => omega
    | succ m ih =>
      rw [sum]
      by_cases z : i=m
      · subst m
        simp [y,b,d,e]
      have := ih (by omega)
      omega
  have ub (i) (_ : i<n) : sum (fun k => y k i) j ≤ incidence (row l) t i := by
    have bound := atMostOne (fun k => (2≤i ∧ l i=t) ∧ f i=k) j
      (fun _ _ le _ u v => Nat.ne_of_lt le (u.2.symm.trans v.2))
    by_cases z : 2≤i ∧ l i=t
    · rw [incidence,if_pos (by simpa [row] using z)]
      exact bound
    have zero (k) : sum (fun a => y a i) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum,ih]; simp [y,z]
    rw [zero]
    exact Nat.zero_le _
  have le := Packing.mono low
  rw [swap] at le
  have unit (k) : sum (fun _ => 1) k = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum,ih]
  rw [unit] at le
  exact Nat.le_trans le (Packing.mono ub)

theorem sortedRows (d : Desc f last q) :
    Aligned (graph f) last q (last+1) f (rank f) := by
  refine ⟨⟨d.1,fun _ _ _ _ _ e => e⟩,?_,?_⟩
  · intro i j u v _ same eq
    have small := higher f u v
    change f i = f j at eq
    rw [eq] at small
    exact Nat.ne_of_lt small same
  intro i x y
  have a := higher f x (show i<last+1 by omega)
  have lim (n) : pop f (f i) n ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [occ]; split <;> omega
  refine ⟨Nat.lt_of_lt_of_le a (lim _),?_⟩
  apply enough f (rank f) (last+1) (rank f i) (f i+1)
  intro k u
  exact hit f (Nat.lt_of_lt_of_le a (d.2 k (f i) (by omega) (d.1 i x y)))

theorem multipartite (lo : 2≤last) (old : Stage T 4 0 last) (hm : 0<m)
    (cap : q+2≤bin (3+2*m) (m+1)) (d : Desc f last q) :
    Exact (graph f) T last m (bill f last m) :=
  aligned lo old hm cap (sortedRows d)

end Parts
