import Optimum

/-! A second lower bound. Even arbitrary simultaneous edits cannot
    attain the linear price once the four row budgets are exhausted. -/
namespace Family
open Handoff Cube Classical
noncomputable section

def group (T U : Table) (last s i : Nat) :=
    Leaf last i ∧ ∀ j, j<4 → j≠s → T j i = U j i

def four (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3

def mark (T U : Table) (last i s : Nat) :=
  if group T U last s i then 1 else 0

theorem double_loss {T U : Table} {a i r s : Nat}
    (hr : r<4) (hs : s<4) (ne : r≠s) (x : T r i ≠ U r i) (y : T s i ≠ U s i) :
    2 ≤ losses T U a i := by
  let P := affected T U a i
  have h := tally_lt P r 4 hr (Or.inr x)
  have k := tally_lt P s 4 hs (Or.inr y)
  change 2 ≤ tally P 4
  by_cases l : r<s
  · have := tally_lt P r s l (Or.inr x); omega
  · have := tally_lt P s r (by omega) (Or.inr y); omega

theorem local_budget (T U : Table) {last i : Nat} (leaf : Leaf last i) :
    8 ≤ 2 * four (mark T U last i) + 3*(losses T U 0 i + losses T U 1 i) := by
  by_cases edit : ∃ r, r<4 ∧ T r i ≠ U r i
  · obtain ⟨r,hr,x⟩ := edit
    by_cases other : ∃ s, s<4 ∧ s≠r ∧ T s i ≠ U s i
    · obtain ⟨s,hs,ne,y⟩ := other
      have := double_loss (a:=0) hs hr ne y x
      have := double_loss (a:=1) hs hr ne y x
      omega
    · have good : group T U last r i :=
        ⟨leaf,fun j l e => Classical.byContradiction (fun n => other ⟨j,l,e,n⟩)⟩
      have := positive (a:=0) hr x
      have := positive (a:=1) hr x
      have k : mark T U last i r = 1 := if_pos good
      unfold four
      rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with e|e|e|e <;> subst r <;> omega
  · have h (s : Nat) : group T U last s i :=
      ⟨leaf,fun j l _ => Classical.byContradiction (fun n => edit ⟨j,l,n⟩)⟩
    simp [four,mark,h]

theorem budget (T U : Table) (last n : Nat) (lim : n≤last+1) :
    8 * (n-2) ≤ 2 * four (fun s => tally (group T U last s) n) + 3 * totalFee T U n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev := ih (by omega)
    by_cases l : 2≤n
    · have cur := local_budget T U (last:=last) (i:=n) ⟨l,by omega⟩
      rw [totalFee,if_pos l]
      unfold four at cur prev ⊢
      unfold mark at cur
      dsimp only at prev
      simp only [tally]
      omega
    · have small : n+1-2=0 := by omega
      rw [small]
      exact Nat.zero_le _

/-- If there are k leaves, 3 fee ≥ 8(k − B − D). -/
theorem boundary {T U : Table} {last m : Nat}
    (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last) (new : Complete U (4+2*m) last) :
    8*(last-1) ≤ 8*(bin (2*m) m + bin (2*m) (m-1)) + 3*totalFee T U (last+1) := by
  have pascal : bin (2*m+1) m = bin (2*m) m + bin (2*m) (m-1) := by
    cases m with
    | zero => omega
    | succ n => rfl
  have h (s) : tally (group T U last s) (last+1) ≤ bin (2*m) m + bin (2*m) (m-1) := by
    have e := joint_bound (s:=s) (P:=group T U last s) lo old new (fun _ x => x)
    rwa [show (2*m+1)/2=m by omega,pascal] at e
  have all := budget T U last (last+1) (by omega)
  unfold four at all
  dsimp only at all
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

/-- Exact threshold for attaining the first lower bound. -/
theorem threshold {T : Table} {last m : Nat}
    (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last) (many : bin (2*m) m ≤ last-1) :
    (∃ U, Complete U (4+2*m) last ∧ totalFee T U (last+1) = 2 * deficit last m) ↔
      deficit last m ≤ 4*bin (2*m) (m-1) := by
  constructor
  · rintro ⟨U,new,cost⟩
    have := boundary hm lo old new
    unfold deficit at *
    omega
  · exact fun h => (optimum hm lo old many h).1

end
end Family
