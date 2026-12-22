import json
import random
import re
from copy import deepcopy
from itertools import product
from pathlib import Path
from unittest import TestCase

import book
import certify
import matching
import migration as M
import outer
import receipts as R
import stress
from demo_data import examples

ROOT = Path(__file__).resolve().parents[1]


def sample():
    return dict(examples())["inventory.json"]


def prices(cfg):
    w = M.inventory(cfg["inventory"])
    return [[[w[a, i, row[a], row[i]] for row in cfg["old"]] for i in range(2, 9)] for a in (0, 1)]


class Repairs(TestCase):
    def test_static_lean_projections(self):
        for name, table in (
            ("fresh", R.fresh(9)),
            ("locked", R.locked(9)),
            ("patched", R.patched()),
            ("planned", R.planned()),
            ("six", R.short_six()),
            ("seven", R.short_seven()),
        ):
            src = "".join(path.read_text() for path in (ROOT / "proof").glob("*.lean"))
            vals = re.findall(r"def " + name + r" : Table := mask (.+)", src)
            self.assertEqual([json.loads(x) for x in vals], [certify.masks(table)], name)
            self.assertFalse(R.missing(table, M.ALL))

    def test_all_pivots_multiple_legacy_tables(self):
        rng = random.Random(123)
        for _ in range(18):
            old = stress.varied(9, rng)
            for i, s in product(range(2, 9), range(4)):
                after = M.repair(old, i, s)
                stress.check(old, after, {i: s})
                changed = R.recalls(old, after, M.OLD)
                self.assertEqual(
                    [x["receipt"] for x in changed], [(a, i, old[s][a], old[s][i]) for a in (0, 1)]
                )

    def test_planners_independently_agree(self):
        rng = random.Random(2199)
        for _ in range(40):
            cfg = sample()
            cfg["old"] = stress.varied(9, rng)
            for w in cfg["inventory"]:
                w[4] = rng.choice((0, None, 3, 10, 100, 9, 7))
            a = M.solve(cfg)
            b = book.best(cfg["old"], 4, prices(cfg))
            c = matching.best_minimum_types(cfg["old"], 4, prices(cfg))
            self.assertEqual(a.get("minimum"), b and b["cost"])
            self.assertEqual(a.get("minimum"), c and c["cost"])

    def test_recall_and_protection(self):
        cfg = sample()
        plan = M.solve(cfg)
        self.assertEqual((plan["minimum"], plan["ties"]), (3, 1))
        self.assertEqual([x["new"] for x in plan["recalled"]], [4, 4])
        self.assertEqual(len(plan["encoder"]), 144)
        for w in cfg["inventory"]:
            w[4] = None
        self.assertNotIn("minimum", M.solve(cfg))
        self.assertIsNone(book.best(cfg["old"], 4, prices(cfg)))
        self.assertIsNone(matching.best_minimum_types(cfg["old"], 4, prices(cfg)))
        with self.assertRaises(ValueError):
            certify.certificate(cfg, M.solve(cfg))
        for w in cfg["inventory"]:
            w[4] = 0
        self.assertEqual(M.solve(cfg)["ties"], 28)

    def test_bad_inventory(self):
        cfg = sample()
        inv = cfg["inventory"]
        for w in (-1, False, 0.1, "1"):
            with self.assertRaises(ValueError):
                M.inventory([*inv[:-1], [*inv[-1][:4], w]])
        for data in (inv[1:], inv + [inv[0]], inv[1:] + [[2, 3, 0, 0, 10]], None):
            with self.assertRaises(ValueError):
                M.inventory(data)
        with self.assertRaises(ValueError):
            M.solve({**cfg, "extra": 0})
        with self.assertRaises(ValueError):
            M.solve(dict(old=[[0] * 9] * 4, inventory=inv))

    def test_row_constraints(self):
        for n, r in ((9, 3), (9, 2), (3, 4), (12, 6), (11, False)):
            with self.assertRaises(ValueError):
                book.validate(R.greedy(n, 1), r)
        old = R.greedy(7, 1)
        for p in ({2: 1, 3: 1, 4: 0}, {0: 0, 3: 2, 4: 1}, {2: 0, 3: True, 4: 2}, {2: 1}):
            with self.assertRaises(ValueError):
                book.construct(old, 2, p)
        with self.assertRaises(ValueError):
            book.best(old, 2, [[[1] * 4] * 5] * 2)
        with self.assertRaises(ValueError):
            book.priced_options(old, 2, [[None]])

    def test_dual_against_full_enumeration(self):
        rng = random.Random(606)
        for k in range(2, 7):
            old = stress.varied(k + 2, rng)
            for _ in range(10):
                c = [
                    [[rng.choice((None, 0, 1, 7, 18)) for _ in range(4)] for _ in range(k)]
                    for _ in (0, 1)
                ]
                opt = matching.best_minimum_types(old, 2, c)
                expected = None
                for code in product(range(5), repeat=k):
                    if code.count(4) != 2 or len(set(code)) != k - 1:
                        continue
                    bills = [c[a][i][s] for i, s in enumerate(code) if s < 4 for a in (0, 1)]
                    if None in bills:
                        continue
                    if expected is None or sum(bills) < expected:
                        expected = sum(bills)
                self.assertEqual(opt and opt["cost"], expected)
                if opt:
                    stress.check(old, opt["rows"], opt["pivots"])
                    self.assertEqual(matching.check(old, 2, c, opt), expected)

    def test_bad_dual_and_wrong_cost(self):
        cfg = sample()
        c = prices(cfg)
        old = cfg["old"]
        p = matching.best_minimum_types(old, 4, c)
        for key in ("level", "cost", "rows"):
            bad = deepcopy(p)
            if key == "level":
                bad["dual"]["level"] += 1
            elif key == "cost":
                bad["cost"] -= 1
            else:
                bad["rows"][0][1] ^= 1
            with self.assertRaises(ValueError):
                matching.check(old, 4, c, bad)

    def test_cost_reversal(self):
        x = outer.boundary_case()
        self.assertLess(x["more_changes"]["price"], x["minimum_price_at_six_types"])


class Curve(TestCase):
    def test_spare_address_frontier(self):
        import curve

        rng = random.Random(92314)
        for n in range(3, 36):
            old = stress.varied(n, rng)
            frozen = deepcopy(old)
            for spares in range(n - 2):
                table, addresses = curve.spare_repair(old, 8, spares)
                self.assertEqual(addresses, list(range(n - spares)) + list(range(n, n + spares)))
                self.assertEqual(len(table), 8)
                self.assertTrue(all(len(x) == n + spares for x in table))
                new = [[line[i] for i in addresses] for line in table]
                self.assertFalse(R.missing(new, R.edges(n, n)))
                self.assertEqual(
                    [x[n - spares : n] for x in table[:4]], [list(x[n - spares :]) for x in old]
                )
                lost = R.recalls(old, table, R.edges(n, 2))
                self.assertEqual(len(lost), curve.minimum(n - spares, 8))
                self.assertEqual(2 * len(curve.changed_readings(old, table)), len(lost))
                directory = curve.identity_directory(addresses)
                self.assertTrue(
                    all(directory[i] == directory[addr] == i for i, addr in enumerate(addresses))
                )
                self.assertEqual(old, frozen)
        self.assertIsNone(curve.spare_repair(stress.varied(36, rng), 8, 33))
        for p in (True, -1, 33):
            with self.assertRaises(ValueError):
                curve.spare_repair(old, 8, p)

    def test_new_issue_at_parked_address(self):
        import curve

        old = sample()["old"]
        table, ids = curve.spare_repair(old, 8, 1)
        reverse = curve.identity_directory(ids)
        self.assertEqual((ids[8], reverse[9], reverse[8]), (9, 8, 8))
        new_code = R.encode(table, (ids[0], ids[8], 0, 1))
        self.assertEqual(new_code, 0)
        self.assertEqual((table[new_code][9], table[new_code][8]), (1, 0))
        self.assertEqual(curve.changed_readings(old, table), [])
        with self.assertRaises(ValueError):
            curve.identity_directory([1, 0, 2])
        with self.assertRaises(ValueError):
            curve.identity_directory([0, 3, 3])

    def test_report_types_and_selected_readings(self):
        import curve

        cfg = sample()
        table = M.solve(cfg)["rows"]
        self.assertEqual(curve.changed_readings(cfg["old"], table), [(6, 2)])
        self.assertEqual(
            [z["receipt"] for z in R.recalls(cfg["old"], table, M.OLD)],
            [(0, 6, 1, 1), (1, 6, 0, 1)],
        )
        for i in (0, 1):
            self.assertEqual(table[2][i], cfg["old"][2][i])
            self.assertEqual(table[4][i], cfg["old"][2][i])
        self.assertEqual((table[2][6], table[4][6]), (0, 1))

    def test_complete_budget(self):
        import curve

        self.assertEqual(
            [curve.minimum(n, 6) for n in range(3, 12)], [0, 0, 2, 4, 6, 8, 12, 16, None]
        )
        self.assertEqual(
            [curve.by_bits(n, 3) for n in (8, 9, 24, 25, 35, 36)], [0, 2, 32, 36, 76, None]
        )
        for bits in range(5):
            self.assertEqual(curve.by_bits(9, bits), [None, None, None, 2, 0][bits])
        self.assertEqual(curve.by_bits(50, 64), 0)
        self.assertEqual(curve.by_bits(2**64, 64), 0)
        for args in [(2, 6), (6, 7), (8, 0), (6, 6.5)]:
            with self.assertRaises(ValueError):
                curve.minimum(*args)

    def test_full_frontier(self):
        import curve

        rng = random.Random(11554)
        for rows, n in [(4, 3), (6, 10), (8, 35), (10, 126)]:
            for _ in range(4):
                old = stress.varied(n, rng)
                frozen = deepcopy(old)
                after = curve.unit_repair(old, rows)
                self.assertEqual(old, frozen)
                self.assertFalse(R.missing(after, R.edges(n, n)))
                self.assertEqual(len(R.recalls(old, after, R.edges(n, 2))), curve.minimum(n, rows))
        with self.assertRaises(ValueError):
            curve.unit_repair([[0, 0, 0]] * 4, 6)
