import Readings

/-! Run lake env lean proof/Review.lean to see the exact definitions and
    theorem signatures used by the examples. n jobs are numbered 0 to n-1.
    Old reports carry two bits. Each physical reading selects only one. -/
namespace Review
open Handoff Family Cube Upgrade Readings Routing

#print Cube.bin
#print Handoff.Covers
#print Handoff.Stage
#print Handoff.Complete
#print Handoff.affected
#print Family.tally
#print Family.losses
#print Family.totalFee
#print Upgrade.price
#print Readings.cells
#print Readings.Identifies
#print Routing.readAt
#check Upgrade.fixed_width
#check Routing.any_routing
#check Routing.routed_lower
#check Readings.cell_lower
#check Readings.unrestricted
#check Readings.joint
#check Readings.even_price
#print Meaning.evaluate
#check Meaning.change_iff
#check Readings.old_failure
#check Readings.new_outputs

/-- Explicit input for any size. Repeat the third column of the
    four-row nine-job example on every ordinary job. -/
def start (r i : Nat) := Instance.original r (min i 2)

theorem starts_exist (last : Nat) : Stage start 4 0 last := by
  constructor
  · exact Instance.start_ok.1
  intro i lo _
  have e : min i 2 = 2 := by omega
  have h := Instance.start_ok.2 2 (by decide) (by decide)
  simpa only [start, Covers,e, show min 0 2 = 0 by decide, show min (0+1) 2 = 1 by decide] using h

/-- A simultaneous budget on damaged report types and changed physical readings. -/
def Within (T : Table) (extra types keys : Nat) : Prop :=
  ∃ a V d, (∀ i, i≤24 → a i < 25+extra) ∧ Identifies 24 a d ∧
    Complete (readAt a V) 8 24 ∧ totalFee T V 25 ≤ types ∧ cells T V 25 ≤ keys

theorem twenty_five (T : Table) (old : Stage T 4 0 24) (types keys : Nat) :
    Within T 0 types keys ↔ 36 ≤ types ∧ 18 ≤ keys := by
  have h := joint (m:=2) (p:=0) (types:=types) (readings:=keys)
    (by decide) (by decide) old
  have capacity : 24+1 ≤ bin (3+2*2) (2+1) := by decide +kernel
  have priceCheck : price (24-1-0) 2 = 36 := by decide +kernel
  rw [priceCheck,and_iff_right capacity] at h
  exact h.trans (by omega)

theorem seven_spare (T : Table) (old : Stage T 4 0 24) (types keys : Nat) :
    Within T 7 types keys ↔ 20 ≤ types ∧ 10 ≤ keys := by
  have h := joint (m:=2) (p:=7) (types:=types) (readings:=keys)
    (by decide) (by decide) old
  have capacity : 24+1 ≤ bin (3+2*2) (2+1) := by decide +kernel
  have priceCheck : price (24-1-7) 2 = 20 := by decide +kernel
  rw [priceCheck,and_iff_right capacity] at h
  exact h.trans (by omega)

/-- A concrete old input with a feasible joint plan and a sharp failed budget. -/
theorem worked :
    Within start 0 36 18 ∧ Within start 7 20 10 ∧
    ¬ Within start 7 19 10 ∧ ¬ Within start 7 20 9 := by
  have h := starts_exist 24
  rw [twenty_five _ h,seven_spare _ h,seven_spare _ h,seven_spare _ h]
  decide +kernel

end Review
