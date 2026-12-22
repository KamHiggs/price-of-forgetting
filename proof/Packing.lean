import Defense

/-!
Disjoint cliques and fractional clique packings. Costs apply to old leaf
cells. Each of those changes forces two separate old edge-row losses.
-/
namespace Packing
open Handoff Family Cube Classical Defense

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

theorem mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i l => h i (by omega)) (h n (by omega))

theorem scale (a n : Nat) (f : Nat → Nat) :
    sum (fun i => a * f i) n = a * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum,Nat.mul_add]

theorem plus (f g : Nat → Nat) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,sum,sum]; omega

theorem swap (f : Nat → Nat → Nat) (n h : Nat) :
    sum (fun t => sum (f t) n) h = sum (fun i => sum (fun t => f t i) h) n := by
  induction h with
  | zero =>
    simp only [sum]
    induction n with
    | zero => rfl
    | succ n ih => rw [sum,← ih]
  | succ h ih =>
    rw [sum,ih]
    simp only [sum,plus]

variable {T U : Table} {m last : Nat} {E : Graph}

noncomputable def edits (T U : Table) (i : Nat) :=
  tally (fun s => T s i ≠ U s i) 4

theorem all_cells (T U : Table) (n : Nat) :
    sum (edits T U) n = Readings.cells T U n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,Readings.cells]; rfl

noncomputable def leafBill (T U : Table) (n : Nat) :=
  sum (fun i => if 2≤i then edits T U i else 0) n

theorem bill_bounds (T U : Table) (n : Nat) :
    leafBill T U n ≤ Readings.cells T U n ∧ 2*leafBill T U n ≤ totalFee T U n := by
  let V := Readings.fixed T U
  have h : leafBill T U n = Readings.cells T V n := by
    unfold leafBill
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum,ih,Readings.cells]
      by_cases l : 2 ≤ n
      · simp [edits,V,Readings.fixed,l]
      rw [if_neg l,Readings.zero_count _ _ (fun _ _ => by simp [V,Readings.fixed,show n<2 by omega])]
  rw [h,← Readings.two_per_cell T V n (fun i l _ _ => by simp [V,Readings.fixed,l])]
  refine ⟨Readings.fixed_le _ _ _,?_⟩
  have part (a b : Nat) : losses T V a b ≤ losses T U a b := by
    suffices ∀ j, tally (affected T V a b) j ≤ tally (affected T U a b) j from this 4
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have imp : affected T V a b j → affected T U a b j := by
        unfold affected V Readings.fixed
        split <;> split <;> simp
        · exact Or.inr
        · exact Or.inl
      rw [tally,tally]
      split <;> rename_i hv
      · rw [if_pos (imp hv)]; omega
      split <;> omega
  clear h
  induction n with
  | zero => exact part 0 1
  | succ n ih =>
    rw [totalFee,totalFee]
    have := part 0 n
    have := part 1 n
    split <;> omega

/-- Count only old coordinates of ordinary jobs, even if anchors are changed. -/
theorem clique {P : Nat → Prop}
    (lo : 2≤last) (old : Stage T 4 0 last)
    (leaf : ∀ i, P i → Leaf last i)
    (new : ∀ i j, i<j → j≤last → P i → P j → Covers U (4+2*m) i j) :
    Upgrade.price (tally P (last+1)) m ≤
      2 * sum (fun i => if P i then edits T U i else 0) (last+1) := by
  let V := Readings.fixed T U
  have pairs (i j) (l : i<j) (u : j≤last) (a : P i) (b : P j) :
      Covers V (4+2*m) i j := by
    simpa [Covers,V,Readings.fixed,Nat.not_lt.mpr (leaf _ a).1,Nat.not_lt.mpr (leaf _ b).1] using new i j l u a b
  let keep := fun i => (Leaf last i ∧ ∀ j, j<4 → T j i = V j i) ∧ P i
  let C := fun t i => Prism.member T V last t i ∧ P i
  have b0 := count_of_slots (last+1) (capacity_on lo old P pairs)
  rw [show 2*m/2=m by omega] at b0
  have b1 := count_of_slots (last+1) (Prism.fits_on false lo old P pairs)
  have b2 := count_of_slots (last+1) (Prism.fits_on true lo old P pairs)
  have cost (n : Nat) :
      tally P n ≤ tally keep n + sum (fun i => if P i then edits T U i else 0) n ∧
      2*tally P n ≤ tally (C false) n + tally (C true) n +
        sum (fun i => if P i then edits T U i else 0) n := by
    induction n with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ n ih =>
      simp only [sum,tally]
      by_cases h : P n
      · have l := leaf n h
        have same (a) (ha : a<2) : losses T V a n = edits T U n := by
          unfold losses edits
          have e : affected T V a n = (fun s => T s n ≠ U s n) := by
            funext s
            simp [V,Readings.fixed,affected,ha,l.1]
          rw [e]
        have credit := Prism.local_credits (U:=V) l old
        rw [same 0 (by decide),same 1 (by decide)] at credit
        have atLeast : 1 ≤ (if keep n then 1 else 0) + edits T U n := by
          by_cases e : ∀ j, j<4 → T j n=V j n
          · rw [if_pos (show keep n from ⟨⟨l,e⟩,h⟩)]; omega
          simp only [not_forall] at e
          obtain ⟨j,s,ne⟩ := e
          have z := positive (a:=0) s ne
          rw [same 0 (by decide)] at z
          omega
        have eq (t) : C t n ↔ Prism.member T V last t n := and_iff_left h
        rw [if_pos h,if_pos h]
        simp only [eq]
        by_cases k : keep n <;> simp only [k,if_true,if_false] at atLeast ⊢
        all_goals unfold Prism.credit at credit
        all_goals omega
      · simp only [if_neg h]; omega
  have z := cost (last+1)
  unfold keep C at z
  unfold Upgrade.price
  omega


abbrev Groups := Nat → Nat → Bool

def incidence (g : Groups) (t i : Nat) := if 2 ≤ i ∧ g t i = true then 1 else 0
def count (g : Groups) (t n : Nat) := sum (incidence g t) n
def quotePack (g : Groups) (h n m : Nat) := sum (fun t => Upgrade.price (count g t n) m) h

def Pack (E : Graph) (last : Nat) (g : Groups) (h r : Nat) :=
  (∀ t, t<h → ∀ i j, 2≤i → i<j → j≤last → g t i = true → g t j = true → E i j) ∧
  ∀ i, i≤last → sum (fun t => incidence g t i) h ≤ r

/-- Pack arbitrary cliques, including repeated ones. Multiply both budgets
    by r to support fractional weights with common denominator r. -/
theorem packing {g : Groups} {h r : Nat} (lo : 2≤last) (old : Stage T 4 0 last)
    (pack : Pack E last g h r) (new : Meets (grow E) last (4+2*m) U) :
    quotePack g h (last+1) m ≤ r*totalFee T U (last+1) ∧
    quotePack g h (last+1) m ≤ 2*(r*Readings.cells T U (last+1)) := by
  let f := fun t i => edits T U i * incidence g t i
  have line (t) (l : t<h) : Upgrade.price (count g t (last+1)) m ≤
      2 * sum (f t) (last+1) := by
    let P := fun i => (2≤i ∧ g t i = true) ∧ i≤last
    have z := clique (P:=P) (U:=U) (m:=m) lo old (fun i a => ⟨a.1.1,a.2⟩)
      (fun i j ij u a b => new i j ij u (Or.inr (pack.1 t l i j a.1.1 ij u a.1.2 b.1.2)))
    letI : DecidablePred P := fun i => Classical.propDecidable (P i)
    have eq (n : Nat) (hn : n≤last+1) :
        tally P n = count g t n ∧
        sum (fun i => if P i then edits T U i else 0) n = sum (f t) n := by
      unfold count
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih =>
        obtain ⟨x,y⟩ := ih (by omega)
        simp only [tally,sum,x,y]
        by_cases b : 2≤n ∧ g t n = true
        · simp [P,f,incidence,b,show n≤last by omega]
        simp [P,f,incidence,b]
    rw [(eq _ (by omega)).1,(eq _ (by omega)).2] at z
    exact z
  have out := mono line
  rw [scale,swap] at out
  have bound : sum (fun i => sum (fun t => f t i) h) (last+1) ≤
      r * leafBill T U (last+1) := by
    unfold leafBill
    rw [← scale]
    apply mono
    intro i hi
    unfold f
    rw [scale]
    by_cases a : 2≤i
    · rw [if_pos a,Nat.mul_comm r]
      exact Nat.mul_le_mul_left _ (pack.2 i (by omega))
    rw [if_neg a]
    have zero (n) : sum (fun t => incidence g t i) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum,ih]; simp [incidence,a]
    simp [zero]
  have first := Nat.le_trans out (Nat.mul_le_mul_left 2 bound)
  have v := bill_bounds T U (last+1)
  refine ⟨?_,Nat.le_trans first (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v.1))⟩
  rw [Nat.mul_left_comm] at first
  exact Nat.le_trans first (Nat.mul_le_mul_left _ v.2)

end Packing
