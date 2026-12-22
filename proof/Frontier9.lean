import Frontier

/-! Nine items. A unit charge per legacy type that needs reissue. -/
namespace Frontier9
open Handoff Cube Family Classical
noncomputable section

def edits (T U : Table) (i : Nat) := tally (fun s => T s i ≠ U s i) 4
def receipts (T U : Table) (i : Nat) :=
    tally (fun s => affected T U 0 i s) 4 + tally (fun s => affected T U 1 i s) 4

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + (if n < 2 then 0 else f n)

def fee (T U : Table) := tally (fun s => affected T U 0 1 s) 4 + sum (receipts T U) 9

theorem count_le {P Q : Nat → Prop} (n : Nat) (h : ∀ j, j<n → P j → Q j) :
    tally P n ≤ tally Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have p := ih (fun j l => h j (by omega))
    have now := h n (by omega)
    simp only [tally]
    by_cases x : P n <;> by_cases y : Q n <;> simp [x,y] at now ⊢ <;> omega

theorem twice (T U : Table) : 2 * sum (edits T U) 9 ≤ fee T U := by
  have all (n) : 2 * sum (edits T U) n ≤ sum (receipts T U) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have a (t : Nat) : edits T U n ≤ tally (fun s => affected T U t n s) 4 :=
        count_le _ (fun _ _ h => Or.inr h)
      have h := Nat.add_le_add (a 0) (a 1)
      change edits T U n + edits T U n ≤ receipts T U n at h
      simp only [sum]
      split <;> omega
  unfold fee
  have := all 9
  omega

theorem minimum_changes {T U : Table} (n : Nat) (l : n≤9) :
    tally (touched T U 8) n ≤ sum (edits T U) n ∧
    (tally (touched T U 8) n = sum (edits T U) n →
      ∀ i, 2≤i → i<n → edits T U i ≤ 1) := by
  induction n with
  | zero => simp [sum,tally]
  | succ n ih =>
    obtain ⟨bound,exactPrev⟩ := ih (by omega)
    have present : touched T U 8 n → 2 ≤ n ∧ 1 ≤ edits T U n := by
      rintro ⟨⟨lo,_⟩,r,lr,y⟩
      have := tally_lt (fun s => T s n ≠ U s n) r 4 lr y
      unfold edits
      exact ⟨lo,by omega⟩
    have cur : (if touched T U 8 n then 1 else 0) ≤ (if n < 2 then 0 else edits T U n) := by
      by_cases x : touched T U 8 n
      · obtain ⟨l1,l2⟩ := present x; simp [x,show ¬ n<2 by omega]; omega
      · simp [x]
    rw [tally,sum]
    refine ⟨Nat.add_le_add bound cur,?_⟩
    intro eq i lo hi
    by_cases e : i = n
    · subst i
      rw [if_neg (by omega : ¬n<2)] at eq
      split at eq <;> omega
    · exact exactPrev (by omega) i lo (by omega)

theorem seven_lower {T U : Table} (old : Stage T 4 0 8) (new : Complete U 7 8) :
    8 ≤ fee T U := by
  have cap := capacity (r:=3) (by decide) old new
  have c := count_of_slots 9 cap
  change _ ≤ 3 at c
  have sum9 := total 8 (by decide)
      (P:=fun i => Leaf 8 i ∧ ∀ j, j<4 → T j i = U j i) (Q:=touched T U 8) (by
    intro i
    simp only [touched]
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
  simp only [Nat.reduceAdd,Nat.reduceSub] at sum9
  have h := (minimum_changes (T:=T) (U:=U) 9 (by decide)).1
  have b := twice T U
  omega

theorem eight_lower {T U : Table} (old : Stage T 4 0 8) (new : Complete U 8 8) :
    2 ≤ fee T U := by
  have t := min_touched (m:=2) (by decide) old new
  change 1 ≤ tally (touched T U 8) 9 at t
  have h := (minimum_changes (T:=T) (U:=U) 9 (by decide)).1
  have b := twice T U
  omega

def kept (T U : Table) (i : Nat) := Leaf 8 i ∧ ∀ j, j<4 → T j i = U j i

theorem two_clean {T U : Table} (lt : tally (touched T U 8) 9 ≤ 5) :
    ∃ a b, a<b ∧ kept T U a ∧ kept T U b := by
  have sum9 := total 8 (by decide) (P:=kept T U) (Q:=touched T U 8) (by
    intro i
    simp only [kept,touched]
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
  simp only [Nat.reduceAdd,Nat.reduceSub] at sum9
  obtain ⟨a,aa,x⟩ := locate (kept T U) 9 0 (by omega)
  obtain ⟨b,bb,y⟩ := locate (kept T U) 9 1 (by omega)
  refine ⟨a,b,?_,aa,bb⟩
  apply Classical.byContradiction
  intro bad
  have := tally_mono (kept T U) b a (by omega)
  omega

theorem column_pair {T : Table} (ok : Complete T 6 8) (a b : Nat) (ha : a≤8)
    (hb : b≤8) (ne : a≠b) : Covers T 6 a b := by
  by_cases h : a<b
  · exact ok _ _ h hb
  intro x y
  obtain ⟨r,l,p,q⟩ := ok b a (by omega) ha y x
  exact ⟨r,l,q,p⟩

theorem two_row {T : Table} {a b : Nat} (h : Covers T 6 a b)
    (tie : Tied T 4 a b) :
    T 4 a ≠ T 4 b ∧ T 5 a = T 4 b ∧ T 5 b = T 4 a := by
  obtain ⟨i,l,x,y⟩ := h true false
  obtain ⟨j,m,p,q⟩ := h false true
  have lo : ¬ i<4 := by intro r; have := tie i r; simp [x,y] at this
  have hi : ¬ j<4 := by intro r; have := tie j r; simp [p,q] at this
  have neq : i ≠ j := by intro e; subst j; simp [p] at x
  rcases (show (i=4 ∧ j=5) ∨ (i=5 ∧ j=4) by omega) with ⟨e,f⟩|⟨e,f⟩ <;>
    subst i <;> subst j <;> simp [x,y,p,q]

theorem no_copy {T : Table} {a b r : Nat} (h : Covers T 6 a b)
    (tie : ∀ j, j<4 → j ≠ r → T j a = T j b)
    (x : T 4 a = T 4 b) (y : T 5 a = T 5 b) : False := by
  have sole (i : Nat) (l : i<6) (e : T i a ≠ T i b) : i=r := by
    apply Classical.byContradiction; intro ne
    rcases (show i<4 ∨ i=4 ∨ i=5 by omega) with lt|eq|eq
    · exact e (tie i lt ne)
    · subst i; contradiction
    · subst i; contradiction
  obtain ⟨i,l,f,g⟩ := h true false
  obtain ⟨j,m,p,q⟩ := h false true
  have eq := (sole i l (by simp [f,g])).trans (sole j m (by simp [p,q])).symm
  subst j
  simp [p] at f

/-- With two untouched leaves, two leaves edited only in the same
    position would repeat a suffix across groups differing in one row. -/
theorem six_cells {T U : Table} (old : Stage T 4 0 8) (new : Complete U 6 8) :
    6 ≤ sum (edits T U) 9 := by
  apply Classical.byContradiction
  intro bad
  have hits := min_touched (m:=1) (by decide) old new
  change 5 ≤ tally (touched T U 8) 9 at hits
  obtain ⟨num,light⟩ := minimum_changes (T:=T) (U:=U) 9 (by decide)
  have single := light (by omega)
  obtain ⟨a,b,lt,ka,kb⟩ := two_clean (T:=T) (U:=U) (by omega)
  let V := twist U (T 0)
  have full : Complete V 6 8 := fun i j h u => twist_covers _ (new i j h u)
  have lock := (next_lock (initial T 8) (normalized_stage old) (by omega) (by omega)).2
  have tied (i j s) (hi : Leaf 8 i) (hj : Leaf 8 j) (hs : s<4)
      (eq : (T s i = U s i) ↔ (T s j = U s j)) : V s i = V s j := by
    have z := lock _ _ hi.1 hi.2 hj.1 hj.2 s hs
    unfold norm at z
    have aux : ∀ a b c d x y : Bool, (a ^^ x) = (b ^^ y) →
        ((a=c) ↔ (b=d)) → (c ^^ x) = (d ^^ y) := by decide +kernel
    exact aux _ _ _ _ _ _ z eq
  have ab := two_row (full a b lt kb.1.2) (fun s l =>
    tied a b s ka.1 kb.1 l (iff_of_true (ka.2 s l) (kb.2 s l)))
  let code (i : Nat) := if h : touched T U 8 i then choose h.2 else 4+(V 4 i).toNat
  have desc (i : Nat) (h : Leaf 8 i) :
      code i < 6 ∧ (4 ≤ code i → code i = 4+(V 4 i).toNat) ∧
      (∀ j, j<4 → (T j i ≠ U j i ↔ j=code i)) := by
    by_cases d : touched T U 8 i
    · have p : code i < 4 ∧ T (code i) i ≠ U (code i) i := by
        simpa [code,d] using choose_spec d.2
      refine ⟨by omega,by omega,?_⟩
      intro j l
      constructor
      · intro ne
        let P := fun t => T t i ≠ U t i
        have lim : tally P 4 ≤ 1 := single i h.1 (by have := h.2; omega)
        have r := tally_lt P j 4 l ne
        have t := tally_lt P (code i) 4 p.1 p.2
        by_cases x : j < code i
        · have := tally_lt P j (code i) x ne; omega
        by_cases y : code i < j
        · have := tally_lt P (code i) j y p.2; omega
        omega
      · intro e; rw [e]; exact p.2
    · have e : code i = 4+(V 4 i).toNat := by simp [code,d]
      have bu : (V 4 i).toNat ≤ 1 := by cases V 4 i <;> decide
      refine ⟨by omega,fun _ => e,?_⟩
      intro j l
      exact iff_of_false (fun x => d ⟨h,j,l,x⟩) (by omega)
  apply pigeon 6 (fun i => code (i+2)) (fun i l => (desc _ ⟨by omega,by omega⟩).1)
  intro i j s u eq
  let x := i+2
  let y := j+2
  change code x = code y at eq
  have xx : Leaf 8 x := by unfold Leaf x; omega
  have yy : Leaf 8 y := by unfold Leaf y; omega
  have dx := desc x xx
  have dy := desc y yy
  have xy := two_row (full x y (by unfold x y; omega) yy.2) (fun r l =>
    tied x y r xx yy l (by have := dx.2.2 r l; have := dy.2.2 r l; grind))
  have short : code x < 4 := by
    apply Classical.byContradiction; intro l
    have digit := (dx.2.1 (by omega)).symm.trans (eq.trans (dy.2.1 (by omega)))
    have neq := xy.1
    cases f : V 4 x <;> cases g : V 4 y <;> simp [f,g] at digit neq
  have no (c : Nat) (h : kept T U c) (match4 : V 4 x = V 4 c)
      (match5 : V 5 x = V 5 c) : False := by
    have diff := (dx.2.2 _ short).mpr rfl
    have ne : x ≠ c := by intro e; subst c; exact diff (h.2 _ short)
    apply no_copy (r:=code x) (column_pair full x c xx.2 h.1.2 ne) _ match4 match5
    intro r l nr
    have keep : T r x = U r x := Classical.byContradiction (fun t => nr ((dx.2.2 r l).mp t))
    exact tied x c r xx h.1 l (iff_of_true keep (h.2 _ l))
  have split : (V 4 x = V 4 a ∧ V 4 y = V 4 b) ∨ (V 4 x = V 4 b ∧ V 4 y = V 4 a) := by
    have rule : ∀ i j k l : Bool, i ≠ j → k ≠ l →
        (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by decide
    exact rule _ _ _ _ xy.1 ab.1
  rcases split with ⟨c,d⟩|⟨c,d⟩
  · exact no a ka c (xy.2.1.trans (d.trans ab.2.1.symm))
  · exact no b kb c (xy.2.1.trans (d.trans ab.2.2.symm))

theorem six_lower {T U : Table} (old : Stage T 4 0 8) (new : Complete U 6 8) :
    12 ≤ fee T U := Nat.le_trans (Nat.mul_le_mul_left 2 (six_cells old new)) (twice T U)

end
end Frontier9

namespace Frontier9
open Handoff Family
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def six : Table := mask [16, 190, 381, 291, 456, 199]
def seven : Table := mask [32, 382, 253, 67, 390, 137, 273]
theorem six_ok : Complete six 6 8 := by
  apply sound
  unfold Check
  decide +kernel
theorem seven_ok : Complete seven 7 8 := by
  apply sound
  unfold Check
  decide +kernel

def costAt (T U : Table) (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => costAt T U a b n + (if T n a ≠ U n a ∨ T n b ≠ U n b then 1 else 0)

theorem cost_eq (T U : Table) (a b n : Nat) :
    tally (fun s => affected T U a b s) n = costAt T U a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,costAt,ih]
    by_cases h : affected T U a b n
    · rw [if_pos h]; unfold affected at h; rw [if_pos h]
    · rw [if_neg h]; unfold affected at h; rw [if_neg h]

def totalCost (T U : Table) :=
  costAt T U 0 1 4 + sum (fun i => costAt T U 0 i 4 + costAt T U 1 i 4) 9

theorem total_eq (T U : Table) : fee T U = totalCost T U := by
  unfold fee totalCost receipts
  simp only [cost_eq]

theorem six_cost : fee locked six = 12 := by rw [total_eq]; decide +kernel
theorem seven_cost : fee locked seven = 8 := by rw [total_eq]; decide +kernel
theorem eight_cost : fee locked patched = 2 := by rw [total_eq]; decide +kernel
theorem nine_cost : fee locked locked = 0 := by rw [total_eq]; decide +kernel
end Frontier9
