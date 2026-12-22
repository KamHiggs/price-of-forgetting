import Saturation

/-! Complete the cost curve with balanced, unused, optimally oriented columns. -/
namespace Upgrade
open Handoff Family Cube Classical
noncomputable section

def Half (n : Nat) (f : Word) := weight n f * 2 = n
def Separate (n : Nat) (f g : Word) :=
    (¬∀ j, j<n → f j = g j) ∧ ∃ j, j<n ∧ f j = g j

theorem flip {n : Nat} {f : Word} (h : Half n f) (b : Bool) :
    Half n (fun j => f j ^^ b) := by
  have := complement n f
  unfold Half at *
  cases b <;> simp <;> omega

/-- Index a balanced column up to complementation, using the orientation
    with its last bit set. -/
def tag (n : Nat) (f : Word) := address n (fun j => f j ^^ (!f n))

theorem sep_of_tag {n : Nat} {f g : Word} (ne : tag n f ≠ tag n g) :
    Separate (n+1) f g := by
  have aux (b : Bool) (p : ∀ j, j<n+1 → f j = (g j ^^ b)) : False := by
    apply ne
    apply (unchanged n _).2
    intro i l
    rw [p i (by omega),p n (by omega)]
    cases g i <;> cases g n <;> cases b <;> rfl
  constructor
  · intro h; exact aux false (by simpa using h)
  · apply Classical.byContradiction
    intro h
    apply aux true
    intro j l
    have a : f j ≠ g j := fun e => h ⟨j,l,e⟩
    cases x : f j <;> cases y : g j <;> simp_all

theorem vacancy {m last : Nat} (T : Table)
    (room : last+1 < bin (3+2*m) (m+1)) :
    ∃ f, Half (4+2*m) f ∧ ∀ i, i≤last → Separate (4+2*m) (col T i) f := by
  let n := 3+2*m
  have fresh : ∃ a, a < bin n (m+1) ∧ ∀ i, i≤last → tag n (col T i) ≠ a := by
    apply Classical.byContradiction
    intro no
    have taken (a) : ∃ i, a≤last+1 → i≤last ∧ tag n (col T i) = a := by
      by_cases h : a≤last+1
      · have y : ∃ i, i≤last ∧ tag n (col T i) = a := by
          apply Classical.byContradiction
          intro bad
          exact no ⟨a,Nat.lt_of_le_of_lt h room,fun i l e => bad ⟨i,l,e⟩⟩
        obtain ⟨i,k⟩ := y
        exact ⟨i,fun _ => k⟩
      exact ⟨0,fun t => (h t).elim⟩
    let pick := fun a => choose (taken a)
    have p (a) (h : a≤last+1) : pick a ≤ last ∧ tag n (col T (pick a)) = a :=
      choose_spec (taken a) h
    apply pigeon (last+1) pick (fun i l => Nat.lt_succ_of_le (p i l).1)
    intro i j l u eq
    have z := (p i (by omega)).2
    rw [eq,(p j u).2] at z
    omega
  obtain ⟨a,l,free⟩ := fresh
  obtain ⟨f,w,h⟩ := realize n (m+1) a l
  let g := setLast f n true
  have lastOn : g n = true := by simp [g,setLast]
  have pre : ∀ j, j<n → g j = f j := by
    intro j x; simp [g,setLast,show j≠n by omega]
  have rank : tag n g = a := by simp [tag,lastOn,(unchanged n pre).2,h]
  rw [show 4+2*m = n+1 by unfold n; omega]
  refine ⟨g,?_,fun i u => sep_of_tag (by rw [rank]; exact free i u)⟩
  unfold Half
  rw [weight,lastOn,(unchanged n pre).1,w]
  simp [n]; omega

theorem flip_separate {n : Nat} {f g : Word} (h : Separate n f g) (b : Bool) :
    Separate n f (fun i => g i ^^ b) := by
  cases b
  · simpa using h
  · constructor
    · intro e
      obtain ⟨j,l,x⟩ := h.2
      have z := e j l
      simp [x] at z
    · apply Classical.byContradiction
      intro e
      apply h.1
      intro j l
      by_cases a : f j = g j
      · exact a
      apply False.elim
      apply e
      refine ⟨j,l,?_⟩
      cases x : f j <;> cases y : g j <;> simp_all

def close (f g : Word) := tally (fun i => f i ≠ g i) 4 ≤ 2

theorem orient (f g : Word) : ∃ b, close f (fun j => g j ^^ b) := by
  let P := fun i => f i ≠ g i
  let Q := fun i => f i ≠ (g i ^^ true)
  have count (n) : tally P n + tally Q n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : P n ↔ ¬Q n := by
        unfold P Q
        cases f n <;> cases g n <;> decide
      rw [tally,tally]
      by_cases h : P n <;> by_cases q : Q n <;> simp [h,q] at e ⊢ <;> omega
  by_cases l : tally P 4 ≤ 2
  · exact ⟨false,by simpa [close,P] using l⟩
  · have := count 4; exact ⟨true,show tally Q 4 ≤ 2 by omega⟩
end
end Upgrade

namespace Upgrade
open Handoff Family Cube Classical
noncomputable section

def Valid (T U : Table) (last m : Nat) := Complete U (4+2*m) last ∧
    (∀ i, i≤last → Half (4+2*m) (col U i)) ∧
    (∀ i, i<2 → ∀ j, j<4 → T j i = U j i)

theorem equal_fee {T U V : Table} (n : Nat) (pos : 2≤n)
    (keep : ∀ i, i<n → ∀ j, V j i = U j i) :
    totalFee T V n = totalFee T U n := by
  have good (a b) (x : a<n) (y : b<n) : losses T V a b = losses T U a b := by
    unfold losses
    have eq : affected T V a b = affected T U a b := by
      funext j
      unfold affected
      rw [keep a x,keep b y]
    rw [eq]
  have prev (i) (l : i≤n) : totalFee T V i = totalFee T U i := by
    induction i with
    | zero => exact good 0 1 (by omega) (by omega)
    | succ i ih =>
      rw [totalFee,totalFee,ih (by omega),good 0 i (by omega) (by omega),
          good 1 i (by omega) (by omega)]
  exact prev n (by omega)

theorem expand {T U : Table} {last m : Nat} (lo : 2≤last) (valid : Valid T U last m)
    (space : last+1 < bin (3+2*m) (m+1)) :
    ∃ V, Valid T V (last+1) m ∧ totalFee T V (last+2) ≤ totalFee T U (last+1) + 4 ∧
      ∀ i, i≤last → ∀ j, V j i = U j i := by
  obtain ⟨f,w,sep⟩ := vacancy U space
  obtain ⟨b,small⟩ := orient (col T (last+1)) f
  let g := fun j => f j ^^ b
  let V : Table := fun j i => if i=last+1 then g j else U j i
  have prev (i) (l : i≤last) (j) : V j i = U j i :=
    if_neg (by omega)
  have curr (j) : V j (last+1) = g j := if_pos rfl
  have same (i) (h : i≤last) : col V i = col U i := funext (prev i h)
  have added : col V (last+1) = g := funext curr
  have half (i) (l : i≤last+1) : Half (4+2*m) (col V i) := by
    by_cases x : i≤last
    · rw [same i x]; exact valid.2.1 i x
    · rw [show i=last+1 by omega,added]; exact flip w b
  have keep (i) (l : i<2) (j) (lj : j<4) : T j i = V j i :=
    (valid.2.2 _ l _ lj).trans (prev i (by omega) j).symm
  refine ⟨V,⟨?_,half,keep⟩,?_,prev⟩
  · intro i k h l
    by_cases u : k≤last
    · intro x y
      obtain ⟨j,lj,a,c⟩ := valid.1 i k h u x y
      exact ⟨j,lj,(prev i (by omega) j).trans a,(prev k u j).trans c⟩
    · have s : Separate (4+2*m) (col V i) (col V k) := by
        rw [same i (by omega),show k=last+1 by omega,added]
        exact flip_separate (sep i (by omega)) b
      exact balanced (half _ (by omega)) (half _ l) s.1 s.2
  · have cheap (a) (ha : a<2) : losses T V a (last+1) ≤ 2 := by
      have sub (n) (l : n≤4) : tally (affected T V a (last+1)) n =
          tally (fun j => col T (last+1) j ≠ g j) n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [tally,tally,ih (by omega)]
          have eq : affected T V a (last+1) n ↔ col T (last+1) n ≠ g n := by
            simp [affected,keep a ha n (by omega),curr,col]
          by_cases z : affected T V a (last+1) n
          · rw [if_pos z,if_pos (eq.mp z)]
          · rw [if_neg z,if_neg (mt eq.mpr z)]
      exact le_of_eq_of_le (sub 4 (by omega)) small
    rw [totalFee,if_pos (by omega : 2≤last+1),equal_fee (T:=T) (U:=U) (last+1)
      (by omega) (fun i h => prev i (by omega))]
    have := cheap 0 (by omega)
    have := cheap 1 (by omega)
    omega

end
end Upgrade
