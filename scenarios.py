"""Synthetic, fully specified finite worlds. Public evidence for the experiment."""

from itertools import product


def task(name, events, relation, rule):
    seqs = [s for d in range(3) for s in product(events, repeat=d)]
    return dict(
        name=name,
        events=events,
        horizon=2,
        worlds=[dict(left=a, right=b, outputs=[rule(a, b, t) for t in seqs]) for a, b in relation],
    )


def release(rev, sent, trace):
    # Both sources active at handoff. Current receipts bind to the current revision.
    active = {"report", "backup"}
    applied = sent == "applied"
    for event in trace:
        if event == "ack-" + rev and not applied:
            sent = "received"
        elif event == "apply" and sent == "received":
            applied = True
        elif event == "withdraw-" + rev:
            active.discard("report")
    return [
        "ready",
        sorted(active),
        "done" if applied else "apply" if sent == "received" else "deliver",
    ]


def archive(item, receipt, trace):
    # There are two independent public inspection reports. The desk name
    # co-varies with the item. Only losing both exposes the reserve.
    source = (
        "front"
        if "withdraw-front" not in trace
        else "back"
        if "withdraw-back" not in trace
        else "reserve"
        if receipt.endswith("+")
        else "none"
    )
    return [
        "hold" if source == "none" else "ready",
        source,
        "inspect" if source == "none" else "none",
    ]


def ticket(batch, route, trace):
    # A return can reach either of two adjacent depots. The counter staff
    # have only the depot note. Incoming lane-specific scans can settle it.
    valid = route[-1] == batch[-1]
    approved = "scan-" + batch[-1] in trace and valid
    cancelled = "cancel-" + route[-1] in trace
    if cancelled:
        return ["cancelled", "return", "notify"]
    return ["ready", "scan", "send"] if approved else ["pending", "none", "wait"]


def cases():
    yield task(
        "two-roll archive",
        ["withdraw-front", "withdraw-back", "stale", "other"],
        [("A", "A+"), ("B", "B-")],
        archive,
    )
    yield task(
        "release receipts",
        ["ack-v1", "ack-v2", "apply", "withdraw-v1", "withdraw-v2", "other"],
        product(["v1", "v2"], ["queued", "received", "applied"]),
        release,
    )
    yield task(
        "depot cycle",
        ["scan-0", "scan-1", "scan-2", "cancel-0", "cancel-1", "cancel-2"],
        [(f"b{x}", f"d{y}") for x in range(3) for y in (x, (x + 1) % 3)],
        ticket,
    )
    yield task(
        "archive with overlap",
        ["withdraw-front", "withdraw-back", "stale", "other"],
        [("A", "A+"), ("B", "A+"), ("B", "B-"), ("C", "C+"), ("D", "D-")],
        archive,
    )
    yield task(
        "full switches",
        ["mirror", "idle"],
        product("01", "01"),
        lambda a, b, t: [int(a) ^ int(b) ^ (t.count("mirror") % 2), "switch", "none"],
    )
