import Slots

/-! An exact minimum number of old pair/row receipts to recall.
    Each old edge uses all four rows exactly once. -/
namespace Family
open Handoff Cube Classical
noncomputable section

def losses (T U : Table) (a b : Nat) := tally (affected T U a b) 4

def totalFee (T U : Table) : Nat → Nat
  | 0 => losses T U 0 1
  | n+1 => totalFee T U n + (if 2≤n then losses T U 0 n + losses T U 1 n else 0)

theorem positive {T U : Table} {a i r : Nat} (hr : r<4) (diff : T r i ≠ U r i) :
    1 ≤ losses T U a i := by
  have h := tally_lt (affected T U a i) r 4 hr (Or.inr diff)
  unfold losses
  omega

theorem fee_lower {T U : Table} {last : Nat} (n : Nat) :
    2 * tally (touched T U last) n ≤ totalFee T U n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [totalFee,tally]
    by_cases h : touched T U last n
    · rw [if_pos h,if_pos h.1.1]
      obtain ⟨_,r,l,e⟩ := h
      have := positive (a:=0) l e
      have := positive (a:=1) l e
      omega
    · rw [if_neg h]
      omega

theorem count_one (P : Nat → Prop) (q n : Nat) (h : ∀ r, r<n → (P r ↔ r=q)) :
    tally P n = if q<n then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih (fun r l => h r (by omega))]
    have := h n (by omega)
    by_cases c : P n <;> simp [c] at this ⊢ <;> split <;> split <;> omega

theorem exact_fee {T U : Table} {p : Nat → Nat} {last : Nat}
    (sel : Selection p last) (plan : ExactEdits T U p) (n : Nat) (lim : n ≤ last+1) :
    totalFee T U n = 2 * tally (chosen p last) n := by
  have simple (a i : Nat) (ha : p a = 4) :
      losses T U a i = if p i < 4 then 1 else 0 := by
    apply count_one
    intro r l
    unfold affected
    rw [plan _ _ l,plan _ _ l,ha]
    omega
  induction n with
  | zero => simp [totalFee,simple 0 1 sel.1,sel.2.1,tally]
  | succ n ih =>
    rw [tally,totalFee,ih (by omega),simple _ _ sel.1,simple _ _ sel.2.1]
    by_cases l : 2 ≤ n
    · have leaf : Leaf last n := ⟨l,by omega⟩
      rw [if_pos l]
      by_cases z : p n < 4
      · rw [if_pos (show chosen p last n from ⟨leaf,z⟩),if_pos z]; omega
      · have hz : ¬chosen p last n := fun h => z h.2
        rw [if_neg hz,if_neg z]; omega
    · have no : ¬ Leaf last n := fun h => l h.1
      simp [chosen,no,l]

def spread (d w i : Nat) :=
  if i<2 ∨ d+2≤i then 4 else
  if i<2+w then 0 else if i<2+2*w then 1 else if i<2+3*w then 2 else 3

theorem spread_info {d w last : Nat} (room : d ≤ 4*w) :
    Selection (spread d w) last ∧
    (∀ s, s<4 → tally (fiber (spread d w) last s) (last+1) ≤ w) := by
  constructor
  · refine ⟨rfl,rfl,?_⟩
    intro i _
    unfold spread
    repeat' first | split | decide
  intro s L
  have slot (i) (h : fiber (spread d w) last s i) :
      2+s*w ≤ i ∧ i < 2+s*w+w := by
    obtain ⟨_,a⟩ := h
    unfold spread at a
    split at a
    · omega
    · split at a
      · subst s; simp; omega
      · split at a
        · subst s; simp; omega
        · split at a <;> subst s <;> omega
  apply count_of_slots
  refine ⟨fun i => i-(2+s*w),fun i h => ?_,?_⟩
  · have := slot _ h; dsimp; omega
  · intro i j a b eq
    dsimp at eq
    have := slot _ a
    have := slot _ b
    omega

theorem spread_count {d w last : Nat} (n : Nat) (lim : n≤last+1) :
    tally (chosen (spread d w) last) n = min d (n-2) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih (by omega)]
    have cond : chosen (spread d w) last n ↔ 2≤n ∧ n<d+2 := by
      unfold chosen Leaf spread
      repeat' first | split | omega
    by_cases h : chosen (spread d w) last n
    · rw [if_pos h]; have k := cond.mp h; omega
    · rw [if_neg h]; have k := mt cond.mpr h; omega

/-- In the wider band B ≤ k ≤ B+4D the exact type-recall cost is 2(k−B).
    The lower bound ranges over all complete tables, including anchor changes. -/
theorem optimum {T : Table} {last m : Nat}
    (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last)
    (many : bin (2*m) m ≤ last-1) (room : deficit last m ≤ 4*bin (2*m) (m-1)) :
    (∃ U, Complete U (4+2*m) last ∧ totalFee T U (last+1) = 2 * deficit last m) ∧
    (∀ V, Complete V (4+2*m) last → 2 * deficit last m ≤ totalFee T V (last+1)) := by
  constructor
  · let p := spread (deficit last m) (bin (2*m) (m-1))
    obtain ⟨sel,fit⟩ := spread_info (last:=last) room
    have num : tally (chosen p last) (last+1) = deficit last m := by
      rw [spread_count _ (by omega)]
      unfold deficit; omega
    have kept : tally (fiber p last 4) (last+1) = bin (2*m) m := by
      have t := total last lo (P:=fiber p last 4) (Q:=chosen p last) (by
        intro i
        by_cases l : Leaf last i
        · have bound : p i ≤ 4 := sel.2.2 i l.2
          simp [fiber,chosen,l]; omega
        · simp [fiber,chosen,l])
      unfold deficit at num
      omega
    obtain ⟨U,full,ed⟩ := (exact_slots hm lo old sel kept).mpr fit
    exact ⟨U,full,(exact_fee sel ed _ (by omega)).trans (congrArg (2*·) num)⟩
  · intro V valid
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (min_touched lo old valid)) (fee_lower _)

end
end Family
