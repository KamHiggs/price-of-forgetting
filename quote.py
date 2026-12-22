"""Compute a unit reissue quote or emit a Lean statement for a bit budget.

Only public integer parameters appear in the Lean instance. It covers every
valid four-row old table on that many items, regardless of its orientation.
"""

import argparse
import json

import curve


def quote(items, bits, spares=0):
    stable = curve.by_bits(items, bits)
    if type(spares) is not int or not 0 <= spares <= items - 3:
        raise ValueError("spares must leave two anchors and at least one other job")
    fee = None if stable is None else curve.by_bits(items - spares, bits)
    total = 4 * (2 * items - 3)
    return dict(
        items=items,
        code_bits=bits,
        address_bits=(items + spares - 1).bit_length(),
        spares=spares,
        requires_generation_aware_issuer=spares > 0,
        stable_address_bits=(items - 1).bit_length(),
        stable_minimum_types=stable,
        types_saved=None if fee is None else stable - fee,
        old_types=total,
        possible=fee is not None,
        minimum_types=fee,
        old_readings=4 * items,
        minimum_changed_readings=None if fee is None else fee // 2,
        stable_changed_readings=None if stable is None else stable // 2,
        retained_types=None if fee is None else total - fee,
    )


def statement(items, bits, claimed):
    """A false numerical claim must not change the question being asked."""
    if (
        type(items) is not int
        or not 3 <= items <= 10**9
        or type(bits) is not int
        or not 0 <= bits <= 4
    ):
        raise ValueError("proof generator supports 3..1e9 items and 0..4 bits")
    if claimed is not None and (type(claimed) is not int or not 0 <= claimed <= 10**10):
        raise ValueError("invalid price")
    last = items - 1
    intro = f"""import Width

/- {items} jobs, {bits} code bits. All original tables satisfying the contract. -/
namespace Quote
open Upgrade Handoff Family
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
"""
    new = f"Complete U (2^{bits}) {last}"
    cost = f"totalFee T U {items}"
    old = f"(old : Stage T 4 0 {last})"
    if claimed is None:
        return (
            intro
            + f"""
theorem impossible {{T : Table}} {old} :
    ¬ ∃ U, {new} := by
  rintro ⟨U,h⟩
  have fit := (fixed_width (bits:={bits}) (limit:={cost}) (by decide) old).mp
    ⟨U,h,Nat.le_refl _⟩
  have no : ¬ fitsBits ({last}-1) {bits} ({cost}) := by
    unfold fitsBits
    first
    | exact fun p => (by decide : ¬ 2≤{bits}) p.1
    | exact fun p => (by decide : ¬ ({last}-1=1)) p.2
    | rw [if_neg (by decide : {bits}≠2)]
      exact fun p => (by decide +kernel : ¬ {last}-1+2 ≤
        Cube.bin (3+2*((2^{bits}-4)/2)) ((2^{bits}-4)/2+1)) p.2.1
  exact no fit

end Quote
"""
        )
    if claimed == 0:
        return (
            intro
            + f"""
theorem no_reissue {{T : Table}} {old} :
    ∃ U, {new} ∧ {cost} ≤ 0 := by
  apply (fixed_width (bits:={bits}) (limit:=0) (by decide) old).mpr
  unfold fitsBits
  decide +kernel

end Quote
"""
        )
    return (
        intro
        + f"""
theorem exact_minimum {{T : Table}} {old} :
    (∃ U, {new} ∧ {cost} ≤ {claimed}) ∧
    ¬ (∃ U, {new} ∧ {cost} ≤ {claimed - 1}) := by
  constructor
  · apply (fixed_width (bits:={bits}) (limit:={claimed}) (by decide) old).mpr
    unfold fitsBits
    decide +kernel
  · intro bad
    have fit := (fixed_width (bits:={bits}) (limit:={claimed - 1}) (by decide) old).mp bad
    have no : ¬ fitsBits ({last}-1) {bits} {claimed - 1} := by
      unfold fitsBits
      decide +kernel
    exact no fit

end Quote
"""
    )


def spare_statement(items, bits, spares, claimed):
    """Use all original jobs in the capacity test, including reassigned jobs."""
    if (
        type(items) is not int
        or not 3 <= items <= 10**9
        or type(bits) is not int
        or bits not in (3, 4)
    ):
        raise ValueError("spare-ID proof generator supports 3..1e9 items and 3 or 4 bits")
    if type(spares) is not int or not 0 < spares <= items - 3:
        raise ValueError("expected 1..items-3 spares")
    if claimed is not None and (type(claimed) is not int or not 0 <= claimed <= 10**10):
        raise ValueError("invalid price")
    last, m = items - 1, (2**bits - 4) // 2
    verdict = "False" if claimed is None else f"{claimed} ≤ limit"
    header = f"""import Routing

/- {items} jobs, {bits} code bits, {spares} extra addresses. Only new issues use them.
   New job-only address maps can use any IDs from 0 to {items + spares - 1}. -/
namespace AddressQuote
open Upgrade Handoff Family Cube
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem with_spares {{T : Table}} (old : Stage T 4 0 {last}) (limit : Nat) :
    (∃ a V, (∀ i, i≤{last} → a i < {items + spares}) ∧
      Complete (Routing.readAt a V) (2^{bits}) {last} ∧ totalFee T V {items} ≤ limit) ↔
      {verdict} := by
  rw [show 2^{bits} = 4+2*{m} by decide]
  have result := Routing.any_routing (m:={m}) (limit:=limit) (p:={spares})
    (by decide) (by decide) old
  change (∃ a V, (∀ i, i≤{last} → a i < {last}+1+{spares}) ∧
    Complete (Routing.readAt a V) (4+2*{m}) {last} ∧ totalFee T V ({last}+1) ≤ limit) ↔ _
  rw [result]
"""
    room = f"{last}+1 ≤ bin (3+2*{m}) ({m}+1)"
    if claimed is None:
        tail = f"""  have empty : ¬ ({room}) := by decide +kernel
  simp only [empty, false_and]"""
    else:
        tail = f"""  have ok : {room} := by decide +kernel
  have expected : price ({last}-1-{spares}) {m} = {claimed} := by decide +kernel
  simp only [ok, true_and, expected]"""
    return header + tail + "\n\nend AddressQuote\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("items", type=int)
    p.add_argument("bits", type=int)
    p.add_argument(
        "--spares", type=int, default=0, help="fresh IDs for new issues of selected jobs"
    )
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    try:
        q = quote(args.items, args.bits, args.spares)
        if args.lean and args.spares:
            print(spare_statement(args.items, args.bits, args.spares, q["minimum_types"]), end="")
        elif args.lean:
            print(statement(args.items, args.bits, q["minimum_types"]), end="")
        else:
            print(json.dumps(q, indent=2))
    except ValueError as error:
        p.error(str(error))


if __name__ == "__main__":
    main()
