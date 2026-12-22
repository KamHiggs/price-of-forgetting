import Routing

/-! Pair types, physical decoder cells and logical identity.
    A changed reading counts one physical ID and old numeric code once.
    No multiplicity of issued copies appears in either objective. -/
namespace Readings
open Handoff Family Cube Routing Upgrade Classical
noncomputable section

variable {last p m : Nat} {a : Nat → Nat} {T V : Table}

/-- Count changed cells of the first n physical columns at old rows 0..3. -/
def cells (T V : Table) : Nat → Nat
  | 0 => 0
  | n+1 => cells T V n + tally (fun r => T r n ≠ V r n) 4

def fixed (T V : Table) : Table := fun r i => if i<2 then T r i else V r i

theorem zero_count (P : Nat → Prop) (n : Nat) (same : ∀ r, r<n → ¬ P r) :
    tally P n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih (fun r x => same r (by omega)), if_neg (same n (by omega))]

/-- When anchor bits agree, each changed reading affects exactly two types. -/
theorem two_per_cell (T V : Table) (n : Nat)
    (agree : ∀ i, i<2 → ∀ r, r<4 → T r i = V r i) :
    totalFee T V n = 2 * cells T V n := by
  have clear (i : Nat) (hi : i<2) :
      tally (fun r => T r i ≠ V r i) 4 = 0 :=
    zero_count _ _ (fun r l => by simp [agree i hi r l])
  have fee (i j : Nat) (hi : i<2) :
      losses T V i j = tally (fun r => T r j ≠ V r j) 4 := by
    have eq (b : Nat) (l : b≤4) :
        tally (affected T V i j) b = tally (fun r => T r j ≠ V r j) b := by
      induction b with
      | zero => rfl
      | succ b ih =>
        rw [tally,tally,ih (by omega)]
        simp [affected, agree i hi b (by omega)]
    exact eq _ (by decide)
  induction n with
  | zero => rw [totalFee,fee 0 1 (by decide),clear 1 (by decide)]; rfl
  | succ n ih =>
    rw [totalFee,cells,ih]
    by_cases l : 2≤n
    · rw [if_pos l,fee 0 n (by decide),fee 1 n (by decide)]
      omega
    · rw [if_neg l,clear n (by omega)]
      omega

theorem fixed_le (T V : Table) (n : Nat) : cells T (fixed T V) n ≤ cells T V n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [cells,cells]
    by_cases h : n<2
    · apply Nat.add_le_add ih
      rw [zero_count _ _ (fun r _ => by simp [fixed,h])]
      exact Nat.zero_le _
    · apply Nat.add_le_add ih
      simp [fixed,h]

/-- Freeze the anchor cells for counting only. The active leaf addresses
    alone force the lower bounds, even if the issuer reassigns anchors. -/
theorem cell_lower (lo : 2≤last) (old : Stage T 4 0 last)
    (size : ∀ i, i≤last → a i < last+1+p)
    (new : Complete (readAt a V) (4+2*m) last) :
    price (last-1-p) m ≤ 2*cells T V (last+1) := by
  let U := fixed T V
  let L := fun i => Live a last i ∧ 2≤i
  have pairs (i j : Nat) (l : i<j) (_ : j≤last) (hi : L i) (hj : L j) :
      Covers U (4+2*m) i j := by
    have li : ¬ i<2 := Nat.not_lt.mpr hi.2
    have lj : ¬ j<2 := Nat.not_lt.mpr hj.2
    simpa only [U,Covers,fixed,li,lj,if_false] using
      live_pairs new i j l hi.1 hj.1
  have bound {P : Nat → Prop} {b : Nat} (leaf : ∀ i, P i → 2≤i)
      (fit : Fits (fun i => P i ∧ L i) b) : tally P (last+1) ≤ b+p := by
    obtain ⟨f,lt,inj⟩ := fit
    apply slack size new
    exact ⟨f,fun i h => lt i ⟨h.1,h.2,leaf i h.1⟩,
      fun i j h g => inj i j ⟨h.1,h.2,leaf i h.1⟩ ⟨g.1,g.2,leaf j g.1⟩⟩
  have colors := capacity_on (U:=U) (r:=2*m) lo old L pairs
  rw [show 2*m/2=m by omega] at colors
  have := bound (fun _ h => h.1.1) colors
  have := split_leaves (U:=U) lo (T:=T)
  have := fee_lower (T:=T) (U:=U) (last:=last) (last+1)
  have count (t : Bool) := bound (fun _ h => h.1.1)
    (Prism.fits_on (U:=U) (m:=m) t lo old L pairs)
  have := count true
  have := count false
  have := Prism.sum_credits (U:=U) old
  have := two_per_cell T U (last+1) (fun i h _ _ => by simp [U,fixed,h])
  have limit : cells T U (last+1) ≤ cells T V (last+1) := fixed_le _ _ _
  unfold price
  omega

/-- An address-only directory can decode job identity for both generations. -/
def Identifies (last : Nat) (a d : Nat → Nat) : Prop :=
  ∀ i, i≤last → d i = i ∧ d (a i) = i

def directory (last cut addr : Nat) :=
  if addr≤last then addr else addr-last+cut

theorem identity (last cut : Nat) :
    Identifies last (Spare.addressOf last cut) (directory last cut) := by
  intro i l
  by_cases kept : i≤cut
  · simp [directory,Spare.addressOf,kept,l]
  · have extra : ¬last+(i-cut)≤last := by omega
    simp [directory,Spare.addressOf,kept,l,extra]
    omega

/-- Thresholds for both objectives, with one ID directory for both generations.
    Cell counts are expressed as a doubled budget to keep all arithmetic exact. -/
theorem joint {types readings : Nat} (hm : 0<m) (room : p+2≤last)
    (old : Stage T 4 0 last) :
    (∃ a V d, (∀ i, i≤last → a i < last+1+p) ∧
      Identifies last a d ∧ Complete (readAt a V) (4+2*m) last ∧
      totalFee T V (last+1) ≤ types ∧ cells T V (last+1) ≤ readings) ↔
    last+1 ≤ bin (3+2*m) (m+1) ∧ price (last-1-p) m ≤ types ∧
      price (last-1-p) m ≤ 2*readings := by
  constructor
  · rintro ⟨a,V,d,h,_,c,b,l⟩
    have := cell_lower (by omega) old h c
    exact ⟨necessary c,Nat.le_trans (routed_lower (by omega) old h c) b,by omega⟩
  · rintro ⟨cap,b,cell⟩
    let cut := last-p
    have lo : 2≤cut := by unfold cut; omega
    have le : cut≤last := by unfold cut; omega
    have base : Stage T 4 0 cut := ⟨old.1,fun i l u => old.2 i l (by omega)⟩
    obtain ⟨U,v,cost⟩ := upper hm lo base (by omega)
    obtain ⟨W,w,keep⟩ := Spare.extend_layout lo le v cap
    let V := Spare.layout last cut T W
    have bill : totalFee T V (last+1) ≤ price (last-1-p) m := by
      unfold V
      rw [Spare.same_bill lo le w,equal_fee (T:=T) (U:=U) (V:=W) (cut+1)
          (by omega) (fun i h => keep i (by omega)),show last-1-p=cut-1 by unfold cut; omega]
      exact cost
    have keepA (i : Nat) (h : i<2) (r : Nat) (l : r<4) : T r i = V r i := by
      simp [V,Spare.layout,show i≤cut by omega,w.2.2 i h r l]
    have := two_per_cell T V (last+1) keepA
    refine ⟨Spare.addressOf last cut,V,directory last cut,?_,identity last cut,?_,
      by omega,by omega⟩
    · intro i hi
      simp only [Spare.addressOf,cut]
      split <;> omega
    · change Complete (Spare.via last cut (Spare.layout last cut T W)) _ _
      rw [Spare.reads_new last cut le]
      exact w.1

/-- Dropping the identity requirement cannot improve either threshold.
    This relaxed problem asks only for bit coverage at new addresses.
    The reverse implication uses a plan with the stronger identity guarantee. -/
theorem unrestricted {types readings : Nat} (hm : 0<m) (room : p+2≤last)
    (old : Stage T 4 0 last) :
    (∃ a V, (∀ i, i≤last → a i < last+1+p) ∧
      Complete (readAt a V) (4+2*m) last ∧
      totalFee T V (last+1) ≤ types ∧ cells T V (last+1) ≤ readings) ↔
    last+1 ≤ bin (3+2*m) (m+1) ∧ price (last-1-p) m ≤ types ∧
      price (last-1-p) m ≤ 2*readings := by
  constructor
  · rintro ⟨a,V,h,c,b,l⟩
    have := cell_lower (by omega) old h c
    exact ⟨necessary c,Nat.le_trans (routed_lower (by omega) old h c) b,by omega⟩
  · intro h
    obtain ⟨a,V,d,s,_,c,b,l⟩ := (joint (types:=types) (readings:=readings) hm room old).mpr h
    exact ⟨a,V,s,c,b,l⟩

theorem even_price (k m : Nat) : price k m = 2*(price k m / 2) := by
  unfold price
  omega

/-- New issues decode to the correct logical job's basis, decision and duty
    for every finite event list, even at an alias address. -/
theorem new_outputs {d : Nat → Nat} (ids : Identifies last a d)
    (new : Complete (readAt a V) (4+2*m) last)
    (i j : Nat) (l : i<j) (u : j≤last) (x y : Bool) :
    ∃ r, r<4+2*m ∧ ∀ xs : List Event,
      Meaning.evaluate (d (a i)) (V r (a i)) xs = Meaning.evaluate i x xs ∧
      Meaning.evaluate (d (a j)) (V r (a j)) xs = Meaning.evaluate j y xs := by
  obtain ⟨r,h,g,f⟩ := new i j l u x y
  unfold readAt at g f
  refine ⟨r,h,fun xs => ?_⟩
  rw [(ids i (by omega)).2,(ids j u).2,g,f]
  exact ⟨rfl,rfl⟩

theorem old_failure {d : Nat → Nat} (ids : Identifies last a d)
    (i r : Nat) (u : i≤last) (xs : List Event) :
    Meaning.evaluate i (T r i) xs ≠ Meaning.evaluate (d i) (V r i) xs ↔
      T r i ≠ V r i ∧ Event.dropA ∈ xs ∧ Event.dropB ∈ xs := by
  rw [(ids i u).1,Meaning.change_iff]

end
end Readings
