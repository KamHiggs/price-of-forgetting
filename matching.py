"""Least price among minimum-type repairs. Four row budgets, integral flow.

The dual witness gives a lower bound verifiable without trusting the search.
Costs are per (old row, anchor, leaf). None means protected.
"""

from heapq import heappop, heappush
from math import comb

import book


def check(old, r, prices, plan):
    """Check a successful plan against prices and a dual lower bound."""
    d, groups = book.priced_options(old, r, prices)
    p = plan["pivots"]
    cert = plan["dual"]
    limit = comb(r, r // 2 - 1)
    if plan["rows"] != book.construct(old, r, p):
        raise ValueError("table differs from construction")
    alpha = cert["leaf_penalties"]
    beta = cert["row_penalties"]
    level = cert["level"]
    if (
        len(alpha) != len(groups)
        or len(beta) != 4
        or any(type(x) is not int or x < 0 for x in [*alpha, *beta, level, plan["cost"]])
    ):
        raise ValueError("bad prices")
    paid = 0
    for leaf, options in enumerate(groups, 2):
        row_cost = {j: c for c, i, j in options}
        if leaf in p:
            if p[leaf] not in row_cost:
                raise ValueError("protected position")
            paid += row_cost[p[leaf]]
        for j, c in row_cost.items():
            if c + alpha[leaf - 2] + beta[j] < level:
                raise ValueError("dual violated on an eligible edit")
    bound = d * level - sum(alpha) - limit * sum(beta)
    if paid != plan["cost"] or paid != bound:
        raise ValueError("proposed price and lower bound differ")
    return bound


def best_minimum_types(old, r, prices):
    """First minimize number of invalidated types ignoring protection.
    Return None if every minimum-type solution hits a protected type.
    A more disruptive solution can be cheaper or avoid protected types.
    """
    d, groups = book.priced_options(old, r, prices)
    limit = comb(r, r // 2 - 1)
    k = len(groups)
    source = 0
    sink = k + 5
    g = [[] for _ in range(sink + 1)]

    def arc(u, v, n, c):
        a = [v, n, c, len(g[v])]
        g[u].append(a)
        g[v].append([u, 0, -c, len(g[u]) - 1])
        return a

    edges = []
    for leaf, options in enumerate(groups, 2):
        u = leaf - 1
        arc(source, u, 1, 0)
        for c, i, j in options:
            edges.append((i, j, arc(u, k + 1 + j, d + 1, c)))
    for j in range(4):
        arc(k + 1 + j, sink, limit, 0)
    potential = [0] * len(g)
    total = 0
    for _ in range(d):
        distance = [None] * len(g)
        before = [None] * len(g)
        queue = [(0, source)]
        distance[source] = 0
        while queue:
            length, u = heappop(queue)
            if length != distance[u]:
                continue
            if u == sink:
                break
            for a in g[u]:
                v, cap, c, _ = a
                if not cap:
                    continue
                extra = c + potential[u] - potential[v]
                if extra < 0:
                    raise ArithmeticError("negative reduced cost")
                nxt = length + extra
                if distance[v] is None or nxt < distance[v]:
                    distance[v] = nxt
                    before[v] = (u, a)
                    heappush(queue, (nxt, v))
        if distance[sink] is None:
            return None
        t = distance[sink]
        for i, x in enumerate(distance):
            potential[i] += t if x is None else min(x, t)
        v = sink
        while v != source:
            u, a = before[v]
            a[1] -= 1
            g[v][a[3]][1] += 1
            total += a[2]
            v = u
    p = {i: j for i, j, a in edges if a[1] == d}
    level = potential[sink]
    result = dict(
        pivots=p,
        rows=book.construct(old, r, p),
        cost=total,
        dual=dict(
            level=level,
            leaf_penalties=potential[1 : k + 1],
            row_penalties=[level - x for x in potential[k + 1 : sink]],
        ),
    )
    check(old, r, prices, result)
    return result
