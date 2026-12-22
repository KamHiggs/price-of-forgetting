"""Exact joint partitions for small, correlated, two-desk handoffs.

Input JSON is data only. Each feasible pair has an output for each trace,
including the empty trace. Outputs are compared as canonical JSON values.
"""

import argparse
import json
from itertools import product
from pathlib import Path


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False)


def parse(data):
    events = data["events"]
    if (
        type(events) is not list
        or not events
        or len(events) > 20
        or not all(isinstance(v, str) and v for v in events)
        or len(set(events)) != len(events)
    ):
        raise ValueError("use 1..20 distinct nonempty event names")
    horizon = data["horizon"]
    if type(horizon) is not int or not 0 <= horizon <= 3:
        raise ValueError("horizon must be 0, 1, 2 or 3")
    traces = [p for i in range(horizon + 1) for p in product(events, repeat=i)]
    pairs = {}
    for w in data["worlds"]:
        key = w["left"], w["right"]
        if not all(isinstance(x, str) and x for x in key) or key in pairs:
            raise ValueError("each feasible pair must appear exactly once")
        if type(w["outputs"]) is not list or len(w["outputs"]) != len(traces):
            raise ValueError("provide all outputs, including empty history")
        pairs[key] = tuple(map(canonical, w["outputs"]))
    sides = [sorted({k[i] for k in pairs}) for i in (0, 1)]
    if not pairs or max(map(len, sides)) > 5:
        raise ValueError("this exact enumerator takes 1..5 symbols per desk")
    return traces, pairs, sides


def partitions(names):
    """Restricted growth strings enumerate each partition once."""

    def gen(xs, highest):
        if len(xs) == len(names):
            yield dict(zip(names, xs))
        else:
            for i in range(highest + 2):
                yield from gen(xs + [i], max(i, highest))

    return list(gen([], -1))


def bits(k):
    return (k - 1).bit_length()


def width(code):
    return bits(len(set(code.values())))


def collision(traces, pairs, left, right):
    """Compare each member of a rectangle with its representative.

    Any nonconstant prefix differs from the representative on some member.
    Keep the earliest such prefix globally, including length zero.
    """
    seen, best = {}, len(traces)
    result = None
    for (x, y), f in sorted(pairs.items()):
        key = left[x], right[y]
        (a, b), g = seen.setdefault(key, ((x, y), f))
        if f == g:
            continue
        for i in range(best):
            if f[i] != g[i]:
                best = i
                result = dict(
                    feasible=[[a, b], [x, y]],
                    messages=list(key),
                    trace=list(traces[i]),
                    expected=[json.loads(g[i]), json.loads(f[i])],
                )
                break
    return result


def compile_protocol(data):
    traces, pairs, names = parse(data)
    # Interned exact profiles make the partition search independent of trace length.
    distinct = list(dict.fromkeys(pairs.values()))
    index = {p: i for i, p in enumerate(distinct)}
    rows = [(x, y, index[f]) for (x, y), f in pairs.items()]

    def safe(left_code, right_code):
        table = {}
        return all(table.setdefault((left_code[x], right_code[y]), i) == i for x, y, i in rows)

    raw = [dict(zip(side, range(len(side)))) for side in names]
    # A feasible global protocol must remain safe when the other desk sends raw.
    L = [left_code for left_code in partitions(names[0]) if safe(left_code, raw[1])]
    R = [right_code for right_code in partitions(names[1]) if safe(raw[0], right_code)]
    min_left = min(L, key=lambda c: len(set(c.values())))
    min_right = min(R, key=lambda c: len(set(c.values())))
    feasible = {}
    for left_code, right_code in product(L, R):
        if safe(left_code, right_code):
            feasible.setdefault((width(left_code), width(right_code)), (left_code, right_code))
    frontier = [
        p
        for p in sorted(feasible)
        if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in feasible)
    ]
    chosen = min(frontier, key=lambda p: (sum(p), max(p), p))
    left_code, right_code = feasible[chosen]
    decode = {(left_code[x], right_code[y]): i for x, y, i in rows}
    return dict(
        name=data.get("name", "custom"),
        traces=traces,
        raw_bits=sum(map(width, raw)),
        central_bits=bits(len(distinct)),
        profiles=len(distinct),
        worlds=len(rows),
        independent=dict(
            bits=[width(min_left), width(min_right)],
            left=min_left,
            right=min_right,
            counterexample=collision(traces, pairs, min_left, min_right),
        ),
        frontier=frontier,
        joint_bits=sum(chosen),
        widths=chosen,
        left=left_code,
        right=right_code,
        decoder=[[u, v, i] for (u, v), i in sorted(decode.items())],
        answers=[[json.loads(o) for o in f] for f in distinct],
    )


def receive(plan, left_symbol, right_symbol, trace):
    """Use only the notes and observed trace with the compiled common table."""
    if not isinstance(trace, (tuple, list)) or any(not isinstance(event, str) for event in trace):
        raise ValueError("trace must be an event sequence")
    if any(type(v) is not int for v in (left_symbol, right_symbol)):
        raise ValueError("integer symbols required")
    decoder = {(a, b): i for a, b, i in plan["decoder"]}
    try:
        profile = decoder[left_symbol, right_symbol]
        step = [tuple(p) for p in plan["traces"]].index(tuple(trace))
    except (ValueError, KeyError) as exc:
        raise ValueError("unreachable message pair or uncovered trace") from exc
    return plan["answers"][profile][step]


def unique(pairs):
    result = {}
    for k, v in pairs:
        if k in result:
            raise ValueError("duplicate JSON key")
        result[k] = v
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path)
    p.add_argument("--check", type=Path, help="proposed code containing left and right maps")
    args = p.parse_args()
    data = json.loads(args.file.read_text(), object_pairs_hook=unique)
    if args.check:
        test = json.loads(args.check.read_text(), object_pairs_hook=unique)
        traces, pairs, names = parse(data)
        for side, keys in zip(("left", "right"), names):
            code = test[side]
            if set(code) != set(keys) or any(type(x) is not int or x < 0 for x in code.values()):
                raise ValueError("use one nonnegative integer per observation")
        bad = collision(traces, pairs, test["left"], test["right"])
        result = {"safe": bad is None, "counterexample": bad}
    else:
        result = compile_protocol(data)
    print(json.dumps(result, indent=2, allow_nan=False))
    if args.check and not result["safe"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
