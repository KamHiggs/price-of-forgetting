"""Emit a self-contained Lean instance for a feasible nine-ID proposal.

Review the printed rates and table masks against the source inventory.
Only checked integers, booleans and none enter the generated source.
"""

import argparse
import json
from pathlib import Path

from migration import OLD, checked_table, inventory, solve, unique
from receipts import BITS


def masks(rows):
    return [sum(bit << i for i, bit in enumerate(row)) for row in rows]


def certificate(cfg, plan):
    weights = inventory(cfg["inventory"])
    old = checked_table(cfg["old"])
    if "minimum" not in plan:
        raise ValueError("no admissible proposal to certify")
    price = plan["minimum"]
    if type(price) is not int or price < 0:
        raise ValueError("invalid fee")
    rows = plan["rows"]
    if len(rows) != 8 or any(
        len(row) != 9 or any(type(b) is not int or b not in (0, 1) for b in row) for row in rows
    ):
        raise ValueError("bad table")
    lines = []
    for a, b in OLD:
        for x, y in BITS:
            w = weights[a, b, x, y]
            amount = "none" if w is None else "some " + str(w)
            lines.append(
                f"  | {a}, {b}, {str(bool(x)).lower()}, {str(bool(y)).lower()} => {amount}"
            )
    rates = "\n".join(lines)
    return f"""import Billing

/- Generated instance. Item zero is the least significant bit in each row.
   Read each rate as first ID, second ID, first status, second status.
   none protects a receipt type. The checker verifies the displayed numbers. -/
namespace Instance
open Handoff Billing
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def original : Table := mask {masks(old)}
def proposal : Table := mask {masks(rows)}
def rates : Rates
{rates}
  | _, _, _, _ => none

theorem start_ok : Stage original 4 0 8 := by
  have all : ∀ a b : Fin 9, a.val < 2 → a.val < b.val → ∀ u v : Bool,
      ∃ r : Fin 4, original r a = u ∧ original r b = v := by decide +kernel
  have edge (a b : Nat) (ha : a < 2) (hb : b ≤ 8) (h : a < b) : Covers original 4 a b := by
    intro x y
    obtain ⟨r,p,q⟩ := all ⟨a,by omega⟩ ⟨b,by omega⟩ ha h x y
    exact ⟨r.val,r.isLt,p,q⟩
  exact ⟨edge 0 1 (by omega) (by omega) (by omega),
    fun v l u => ⟨edge _ _ (by omega) u (by omega), edge _ _ (by omega) u (by omega)⟩⟩

theorem minimum : optimal rates original proposal {price} := by
  apply certify start_ok
  · apply sound
    unfold Check
    decide +kernel
  · decide +kernel
  · decide +kernel

end Instance
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    config = json.loads(args.file.read_text(), object_pairs_hook=unique)
    print(certificate(config, solve(config)), end="")
