import Width

/-! Trusted generation-aware ID desk. Old receipts always keep their
    addresses. For new issues the final last-cut leaves have spare addresses.
    The lower bound admits arbitrary physical table edits. -/
namespace Spare
open Handoff Family Cube Upgrade Classical
noncomputable section

def addressOf (last cut i : Nat) := if i≤cut then i else last+(i-cut)
def via (last cut : Nat) (V : Table) : Table :=
  fun j i => V j (addressOf last cut i)

def layout (last cut : Nat) (T U : Table) : Table :=
  fun j i => if i≤cut then U j i else if i≤last then T j i else U j (i-last+cut)

theorem reads_new (last cut : Nat) (h : cut≤last) (T U : Table) :
    via last cut (layout last cut T U) = U := by
  funext j i
  by_cases p : i≤cut
  · simp [via,addressOf,layout,p]
  · have a : ¬ last+(i-cut)≤last := by omega
    have b : ¬ last+(i-cut)≤cut := by omega
    have c : i-cut+cut=i := by omega
    simp [via,addressOf,layout,p,a,b,c]

theorem fee_prefix {last cut : Nat} (T V : Table) (lo : 2≤cut) :
    totalFee T (via last cut V) (cut+1) = totalFee T V (cut+1) := by
  apply equal_fee _ (by omega)
  intro i l j
  simp [via,addressOf,show i≤cut by omega]

theorem fee_mono (T V : Table) {a b : Nat} (le : a≤b) : totalFee T V a ≤ totalFee T V b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases eq : a=b+1
    · simp [eq]
    have := ih (by omega)
    rw [totalFee]
    omega

theorem same_bill {T U : Table} {last cut m : Nat}
    (lo : 2≤cut) (le : cut≤last) (v : Valid T U last m) :
    totalFee T (layout last cut T U) (last+1) = totalFee T U (cut+1) := by
  let V := layout last cut T U
  have h (n : Nat) (l : cut≤n) (u : n≤last) : totalFee T V (n+1) = totalFee T U (cut+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n+1=cut
      · rw [e]; apply equal_fee _ (by omega)
        intro i hi j
        simp [V,layout,show i≤cut by omega]
      have no (a) (ha : a<2) : losses T V a (n+1) = 0 := by
        have z (j : Nat) (p : j≤4) : tally (affected T V a (n+1)) j=0 := by
          induction j with
          | zero => rfl
          | succ j prev =>
            have keep : T j a=V j a := by simp [V,layout,show a≤cut by omega,v.2.2 a ha j (by omega)]
            have keep2 : T j (n+1)=V j (n+1) := by simp [V,layout,show ¬n+1≤cut by omega,u]
            have clean : ¬affected T V a (n+1) j := by simp [affected,keep,keep2]
            rw [tally,prev (by omega),if_neg clean]
        exact z _ (by omega)
      rw [totalFee,ih (by omega) (by omega),no 0 (by omega),no 1 (by omega)]
      simp
  exact h last le (by omega)

theorem extend_layout {T U : Table} {cut last m : Nat} (lo : 2≤cut) (le : cut≤last)
    (start : Valid T U cut m) (room : last+1 ≤ bin (3+2*m) (m+1)) :
    ∃ V, Valid T V last m ∧ ∀ i, i≤cut → ∀ j, V j i = U j i := by
  induction last with
  | zero => omega
  | succ n ih =>
    by_cases e : cut=n+1
    · subst cut; exact ⟨U,start,fun _ _ _ => rfl⟩
    have l : cut≤n := by omega
    obtain ⟨V,h,keep⟩ := ih l (by omega)
    obtain ⟨W,w,_,more⟩ := expand (by omega) h (by omega)
    exact ⟨W,w,fun i x j => (more i (by omega) j).trans (keep i x j)⟩

/-- cut = last-p, so p leaves use an extra ID on newly issued receipts.
    Target capacity still depends on all jobs, while the old bill is
    precisely that for the retained prefix. At least one leaf stays. -/
theorem attainable {T : Table} {cut last limit m : Nat} (hm : 0<m)
    (lo : 2≤cut) (le : cut≤last) (old : Stage T 4 0 last) :
    (∃ V, Complete (via last cut V) (4+2*m) last ∧ totalFee T V (last+1) ≤ limit) ↔
    last+1 ≤ bin (3+2*m) (m+1) ∧ price (cut-1) m ≤ limit := by
  have base : Stage T 4 0 cut := ⟨old.1,fun i l u => old.2 i l (by omega)⟩
  constructor
  · rintro ⟨V,new,budget⟩
    have smaller : Complete (via last cut V) (4+2*m) cut :=
      fun i j h l => new i j h (by omega)
    have x := lower lo base smaller
    rw [fee_prefix T V lo] at x
    exact ⟨necessary new,Nat.le_trans x (Nat.le_trans (fee_mono T V (by omega)) budget)⟩
  · rintro ⟨room,under⟩
    obtain ⟨U,v,cost⟩ := upper hm lo base (by omega)
    obtain ⟨W,w,keep⟩ := extend_layout lo le v room
    refine ⟨layout last cut T W,?_,?_⟩
    · rw [reads_new last cut le]; exact w.1
    · rw [same_bill lo le w,equal_fee (T:=T) (U:=U) (V:=W) (cut+1)
          (by omega) (fun i h => keep i (by omega))]
      exact Nat.le_trans cost under
end
end Spare
