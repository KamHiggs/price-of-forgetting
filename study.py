"""Produce deterministic counts and an explicit stale-copy witness."""

import json
from itertools import product

import migration as M
import oracle
import receipts as R
from demo_data import examples
from handoff import canonical, compile_protocol, receive
from scenarios import cases


def require(c, subject):
    if not c:
        raise AssertionError(subject)


def small():
    out = []
    for case in cases():
        p = compile_protocol(case)
        require(oracle.frontier(case) == p["frontier"], "different optimum")
        seen = 0
        for w in case["worlds"]:
            left, right = p["left"][w["left"]], p["right"][w["right"]]
            for trace, expect in zip(p["traces"], w["outputs"]):
                require(receive(p, left, right, trace) == expect, "bad decoding")
                seen += 1
        out.append(
            dict(
                name=case["name"],
                feasible_pairs=p["worlds"],
                checks=seen,
                full_bits=p["raw_bits"],
                central_bits=p["central_bits"],
                optimal_bits=p["joint_bits"],
                frontier=p["frontier"],
                independent_bits=p["independent"]["bits"],
                counterexample=p["independent"]["counterexample"],
                full_fixture_bytes=len(canonical(case).encode()),
                compiled_json_bytes=len(canonical(p).encode()),
            )
        )
    return out


EVENTS = ("withdraw-primary-v2", "withdraw-backup-v2", "withdraw-primary-v1", "other-job")
TRACES = [p for i in range(3) for p in product(EVENTS, repeat=i)]


def replay(selected, status, trace):
    live = ["primary-v2", "backup-v2"]
    for event in trace:
        if event.startswith("withdraw-") and event[9:] in live:
            live.remove(event[9:])
    if live:
        return ["ready", live[0], "none"]
    return ["ready", f"reserve-{selected}", "none"] if status else ["hold", "none", "inspect"]


def decode(table, word, item, trace):
    if EVENTS[0] not in trace:
        return ["ready", "primary-v2", "none"]
    if EVENTS[1] not in trace:
        return ["ready", "backup-v2", "none"]
    if table[word][item]:
        return ["ready", f"reserve-{item}", "none"]
    return ["hold", "none", "inspect"]


def test_table(rows, pairs):
    checked = 0
    for (a, b), (u, v) in product(pairs, R.BITS):
        word = R.encode(rows, (a, b, u, v))
        for i, status in ((a, u), (b, v)):
            for trace in TRACES:
                require(decode(rows, word, i, trace) == replay(i, status, trace), "replay mismatch")
                checked += 1
    return checked


def stale(old, plan):
    lost = plan["recalled"][0]
    a, b, x, y = lost["receipt"]
    word = lost["old"]
    alias = next(
        rec
        for rec in plan["encoder"]
        if rec[4] == word and b in rec[:2] and rec[2 + rec[:2].index(b)] != y
    )
    other = alias[2 + alias[:2].index(b)]
    trace = next(t for t in TRACES if replay(b, y, t) != replay(b, other, t))
    require(
        old[word][b] == y and plan["rows"][word][b] == other and len(trace) == 2,
        "invalid stale witness",
    )
    return dict(
        selected_id=b,
        word=word,
        old_type=[a, b, x, y],
        new_type=alias[:4],
        first_difference=trace,
        old_answer=replay(b, y, trace),
        new_answer=replay(b, other, trace),
    )


def alias_control():
    """Use a spare address for new issues of item 8. This violates ID stability."""
    base = R.greedy(9, 1) + [(0, 0) + row + (0,) for row in R.layers(4, 6)]
    table = [row + (int(i >= 3),) for i, row in enumerate(base)]
    require(not R.recalls(R.greedy(9, 1), table, M.OLD), "lost legacy meaning")
    checks = 0
    for (a, b), (x, y) in product(M.ALL, R.BITS):
        address = 9 if b == 8 else b
        word = R.encode(table, (a, address, x, y))
        for orig, slot, flag in ((a, a, x), (b, address, y)):
            for t in TRACES:
                # Decode the status by address. Reserve names use canonical IDs.
                response = decode(table, word, slot, t)
                if response[1] == "reserve-9":
                    response[1] = "reserve-8"
                require(response == replay(orig, flag, t), "alias mismatch")
                checks += 1
    return dict(
        new_checks=checks,
        legacy_checks=test_table(table, M.OLD),
        code_bits=3,
        address_bits=4,
        addresses=10,
        recalled=0,
        assumption_relaxed="Address desk knows era. New issues for job 8 use address 9.",
    )


def run():
    cfg = dict(examples())["inventory.json"]
    fix = M.solve(cfg)
    old = R.greedy(9, 1)
    tables = [
        ("launch", old, 2),
        ("fresh", R.fresh(9), 8),
        ("locked", R.locked(9), 8),
        ("reissue", fix["rows"], 8),
        ("planned start", R.planned()[:5], 2),
        ("planned end", R.planned(), 8),
        ("six", R.short_six(), 8),
        ("seven", R.short_seven(), 8),
    ]
    tables += [(f"stage {s}", R.greedy(9, s), s * 2) for s in range(2, 5)]
    out = []
    for name, rows, count in tables:
        pairs = R.edges(9, count)
        n = len(rows)
        out.append(
            dict(
                name=name,
                symbols=n,
                status_bits=(n - 1).bit_length(),
                id_bits=4,
                packed_decoder_bits=9 * n,
                pairs=len(pairs),
                answer_checks=test_table(rows, pairs),
                affected_types=(
                    len(R.recalls(old, rows, M.OLD))
                    if name in {"six", "seven", "locked", "reissue", "fresh"}
                    else None
                ),
                rows=["".join(map(str, row)) for row in rows],
            )
        )
    # Growth family. Validate every edge and every preserved prefix.
    growth = []
    for n in [3, 5, 7, 9, 11, 17, 33, 65, 129]:
        g = R.greedy(n, (n - 1) // 2)
        f = R.fresh(n)
        direct = R.locked(n)
        pairs = R.edges(n, n)
        for table in [g, direct, f]:
            require(not R.missing(table, pairs), "uncovered pair")
        for stage in range(1, (n - 1) // 2 + 1):
            now = 1 + 3 * stage
            for a in (2 * stage - 2, 2 * stage - 1):
                for b in range(a + 1, n):
                    require(
                        len({(g[r][a], g[r][b]) for r in (0, now - 3, now - 2, now - 1)}) == 4,
                        "new pair absent",
                    )
        growth.append(dict(items=n, greedy=len(g), direct=len(direct), fresh=len(f)))
    # With an explicit era bit we can safely use two independent decoders.
    era_checks = 0
    for version, table, pairs in [(0, old, M.OLD), (1, R.fresh(9), M.ALL)]:
        for (a, b), (x, y) in product(pairs, R.BITS):
            msg = version * 8 + R.encode(table, (a, b, x, y))
            recovered = (old, R.fresh(9))[msg // 8]
            for item, status in ((a, x), (b, y)):
                for t in TRACES:
                    require(
                        decode(recovered, msg % 8, item, t) == replay(item, status, t),
                        "tag mismatch",
                    )
                    era_checks += 1
    return dict(
        alias=alias_control(),
        era_control=dict(old_bits=2, fresh_bits=3, tagged_common_bits=4, checks=era_checks),
        finite=small(),
        tables=out,
        trace_count=len(TRACES),
        growth=growth,
        oracle=dict(
            fresh_items_at_5_6=[oracle.capacity(n) for n in (5, 6)],
            locked_leaves_at_8_9=[oracle.locked_capacity(n) for n in (4, 5)],
            planned_leaves_at_7_8=[oracle.five_anchors(n) for n in (2, 3)],
        ),
        example=dict(
            cost=fix["minimum"],
            choice=fix["choice"],
            recalled=fix["recalled"],
            witness=stale(old, fix),
        ),
    )


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
