import Alias

/-! Allow any reassignment of new jobs, including both anchors. A routing
    function sees only the job ID. Complete coverage forces injectivity. -/
namespace Routing
open Handoff Cube Family Classical Upgrade
noncomputable section

def readAt (a : Nat → Nat) (V : Table) : Table := fun j i => V j (a i)
def Live (a : Nat → Nat) (last i : Nat) := ∃ j, j≤last ∧ a j=i

variable {last p m : Nat} {a : Nat → Nat} {T V : Table}

theorem injection (new : Complete (readAt a V) (4+2*m) last)
    (i j : Nat) (hi : i≤last) (hj : j≤last) (e : a i=a j) : i=j := by
  by_cases lt : i<j
  · obtain ⟨r,_,h,g⟩ := new i j lt hj false true
    simp [readAt,e] at h g
    grind
  by_cases gt : j<i
  · obtain ⟨r,_,h,g⟩ := new j i gt hi false true
    simp [readAt,e] at h g
    grind
  omega

theorem live_pairs (new : Complete (readAt a V) (4+2*m) last)
    (i j : Nat) (lt : i<j) (li : Live a last i) (lj : Live a last j) :
    Covers V (4+2*m) i j := by
  obtain ⟨x,h,rfl⟩ := li
  obtain ⟨y,g,rfl⟩ := lj
  by_cases e : x=y
  · subst x; omega
  by_cases b : x<y
  · exact new x y b g
  intro s t
  obtain ⟨r,l,u,v⟩ := new y x (by omega) h t s
  exact ⟨r,l,v,u⟩

/-- At most p physical addresses in the entire pool can be inactive. -/
theorem slack (size : ∀ i, i≤last → a i < last+1+p)
    (new : Complete (readAt a V) (4+2*m) last)
    {P : Nat → Prop} {b : Nat}
    (fit : Fits (fun i => P i ∧ Live a last i) b) :
    tally P (last+1) ≤ b+p := by
  let off := fun i => ¬ Live a last i
  have full : last+1 ≤ tally (Live a last) (last+1+p) := by
    let A := fun i => i≤last
    have exactA (n : Nat) (l : n≤last+1) : tally A n = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [tally,if_pos (show A n by unfold A; omega),ih (by omega)]
    have slots := slots_of_count (P:=Live a last) (n:=last+1+p)
      (fun i h => by obtain ⟨j,l,rfl⟩ := h; exact size _ l) (Nat.le_refl _)
    obtain ⟨f,lt,inj⟩ := slots
    have used (i : Nat) (l : A i) : Live a last (a i) := ⟨i,l,rfl⟩
    have fits : Fits A (tally (Live a last) (last+1+p)) :=
      ⟨fun i => f (a i),fun i l => lt _ (used i l),
        fun i j h g e => injection new i j h g (inj _ _ (used i h) (used j g) e)⟩
    simpa only [exactA (last+1) (by omega)] using count_of_slots (last+1) fits
  have complement (n : Nat) : tally off n + tally (Live a last) n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tally,tally]
      by_cases e : Live a last n <;> simp [off,e] at * <;> omega
  have part (n : Nat) : tally P n ≤ tally (fun i => P i ∧ Live a last i) n + tally off n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      simp only [tally]
      by_cases h : P n <;> by_cases e : Live a last n <;> simp only [off,h,e] at * <;> simp_all <;> omega
  have := complement (last+1+p)
  have := tally_mono off (last+1) (last+1+p) (by omega)
  have := count_of_slots (last+1) fit
  have := part (last+1)
  omega

theorem routed_lower (lo : 2≤last) (old : Stage T 4 0 last)
    (size : ∀ i, i≤last → a i < last+1+p)
    (new : Complete (readAt a V) (4+2*m) last) :
    price (last-1-p) m ≤ totalFee T V (last+1) := by
  have routed := fun i j (l : i<j) (_ : j≤last) => live_pairs new i j l
  have colors := capacity_on (U:=V) (r:=2*m) lo old (Live a last) routed
  rw [show 2*m/2=m by omega] at colors
  have first := slack size new colors
  have := split_leaves (U:=V) lo (T:=T)
  have := fee_lower (T:=T) (U:=V) (last:=last) (last+1)
  have count (t : Bool) := slack size new (Prism.fits_on (U:=V) (m:=m)
    t lo old (Live a last) routed)
  have := count true
  have := count false
  have := Prism.sum_credits (U:=V) old
  unfold price
  omega

/-- Even if all jobs can move, a designated extra address for each
    of p ordinary jobs is optimal among all job-only address maps. -/
theorem any_routing {limit : Nat} (hm : 0<m) (room : p+2≤last)
    (old : Stage T 4 0 last) :
    (∃ a V, (∀ i, i≤last → a i < last+1+p) ∧
      Complete (readAt a V) (4+2*m) last ∧ totalFee T V (last+1) ≤ limit) ↔
    last+1 ≤ bin (3+2*m) (m+1) ∧ price (last-1-p) m ≤ limit := by
  constructor
  · rintro ⟨a,V,h,c,b⟩
    exact ⟨necessary c,Nat.le_trans (routed_lower (by omega) old h c) b⟩
  · rintro ⟨cap,b⟩
    let cut := last-p
    have low : 2≤cut := by unfold cut; omega
    have le : cut≤last := by unfold cut; omega
    rw [show last-1-p=cut-1 by unfold cut; omega] at b
    obtain ⟨V,c,g⟩ := (Spare.attainable hm low le old).mpr ⟨cap,b⟩
    refine ⟨Spare.addressOf last cut,V,?_,c,g⟩
    intro i hi
    simp only [Spare.addressOf,cut]
    split <;> omega
end
end Routing
