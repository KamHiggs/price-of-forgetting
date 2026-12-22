import json
from itertools import product
from unittest import TestCase

import handoff as H
import migration
import oracle
import receipts as R
import scenarios
import study
from demo_data import examples


class Protocol(TestCase):
    def test_all_nonempty_relations_with_binary_answers(self):
        # Missing pair, dormant zero, dormant one. 3^6 - 1 nonempty relations.
        names = list(product("AB", "XYZ"))
        checked = 0
        for states in product((None, 0, 1), repeat=6):
            if all(s is None for s in states):
                continue
            data = dict(
                events=["drop"],
                horizon=1,
                worlds=[
                    dict(left=a, right=b, outputs=["same", s])
                    for (a, b), s in zip(names, states)
                    if s is not None
                ],
            )
            p = H.compile_protocol(data)
            self.assertEqual(oracle.frontier(data), p["frontier"])
            for w in data["worlds"]:
                a, b = p["left"][w["left"]], p["right"][w["right"]]
                self.assertEqual(H.receive(p, a, b, ["drop"]), w["outputs"][1])
                self.assertEqual(H.receive(p, a, b, []), "same")
            witness = p["independent"]["counterexample"]
            if witness:
                self.assertEqual(witness["trace"], ["drop"])
                self.assertNotEqual(*witness["expected"])
            checked += 1
        self.assertEqual(checked, 728)

    def test_shortest_distinguishing_trace(self):
        data = next(scenarios.cases())
        p = H.compile_protocol(data)
        self.assertEqual(p["independent"]["bits"], [0, 0])
        self.assertEqual(p["frontier"], [(0, 1), (1, 0)])
        bad = p["independent"]["counterexample"]
        self.assertEqual(bad["trace"], ["withdraw-front", "withdraw-back"])
        for w in data["worlds"]:
            w["outputs"] = w["outputs"][:5]
        data["horizon"] = 1
        self.assertEqual(H.compile_protocol(data)["joint_bits"], 0)
        for w in data["worlds"]:
            w["outputs"] = w["outputs"][:1]
        data["horizon"] = 0
        self.assertEqual(H.compile_protocol(data)["joint_bits"], 0)
        data["worlds"][1]["outputs"] = [False]
        self.assertEqual(H.compile_protocol(data)["independent"]["counterexample"]["trace"], [])

    def test_reject_unreachable_or_uncovered(self):
        plan = H.compile_protocol(next(scenarios.cases()))
        for v in [(9, 0, []), (0, 0, ["?"]), (0, 0, ["other"] * 3), (True, 0, [])]:
            with self.assertRaises(ValueError):
                H.receive(plan, *v)

    def test_malformed_inputs(self):
        data = next(scenarios.cases())
        for patch in (
            dict(horizon=4),
            dict(horizon=False),
            dict(worlds=[]),
            dict(events=["x", "x"]),
            dict(worlds=data["worlds"] * 2),
            dict(events=["x"]),
            dict(horizon=-1),
        ):
            with self.assertRaises(ValueError):
                H.compile_protocol({**data, **patch})
        with self.assertRaises(ValueError):
            json.loads('{"left":1,"left":2}', object_pairs_hook=H.unique)

    def test_unapplied_ack_is_not_completion(self):
        a = scenarios.release
        self.assertEqual(a("v2", "queued", ["ack-v1", "apply"])[2], "deliver")
        self.assertEqual(a("v2", "queued", ["ack-v2", "ack-v2"])[2], "apply")
        self.assertEqual(a("v2", "queued", ["ack-v2", "apply"])[2], "done")
        self.assertEqual(a("v2", "queued", ["apply", "ack-v2"])[2], "apply")
        self.assertEqual(a("v2", "applied", ["withdraw-v2"])[1], ["backup"])

    def test_stale_reissue(self):
        cfg = dict(examples())["inventory.json"]
        plan = migration.solve(cfg)
        old = cfg["old"]
        stale = study.stale(old, plan)
        self.assertEqual((stale["selected_id"], stale["word"]), (6, 2))
        for t in study.TRACES:
            a = study.decode(old, 2, 6, t)
            b = study.decode(plan["rows"], 2, 6, t)
            self.assertEqual(a != b, set(t) == set(study.EVENTS[:2]))
            self.assertEqual(a, study.decode(plan["rows"], 4, 6, t))

    def test_free_era_control(self):
        # The same word means different things with a known generation.
        old = R.greedy(9, 1)
        new = R.fresh(9)
        self.assertNotEqual(
            study.decode(old, 0, 0, study.EVENTS[:2]), study.decode(new, 0, 0, study.EVENTS[:2])
        )
        for t in ([], ["other-job"], ["withdraw-primary-v1"], [study.EVENTS[1]] * 2):
            self.assertEqual(study.replay(0, 0, t), study.replay(0, 1, t))
