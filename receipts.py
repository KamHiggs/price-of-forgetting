"""Fixed-slot receipt tables. No model, network or external data is used."""

from itertools import combinations, product
from math import comb

BITS = tuple(product((0, 1), repeat=2))


def edges(n, promoted):
    return tuple((a, b) for a, b in combinations(range(n), 2) if a < promoted)


def greedy(n, steps):
    """Promote two IDs each round. All existing rows keep their meanings."""
    if n < 3 or not 1 <= steps <= (n - 1) // 2:
        raise ValueError("each promotion needs at least three remaining IDs")
    return [(0,) * n] + [
        tuple(int(min(2, max(0, i - 2 * stage)) != zero) for i in range(n))
        for stage in range(steps)
        for zero in range(3)
    ]


def layers(r, size):
    """Distinct balanced columns. Equal weight prevents containment."""
    cols = list(combinations(range(r), r // 2))[:size]
    if len(cols) != size:
        raise ValueError("not enough distinct columns")
    return [tuple(int(i in col) for col in cols) for i in range(r)]


def suffix_size(k):
    r = 0
    while comb(r, r // 2) < k:
        r += 1
    return r


def locked(n):
    """One-shot extension from the first four rows."""
    return greedy(n, 1) + [(0, 0) + row for row in layers(suffix_size(n - 2), n - 2)]


def fresh(n):
    """Classic strength-two binary array. Use one common 1 in each column."""
    r = 4
    while comb(r - 1, r // 2 - 1) < n:
        r += 1
    cols = list(combinations(range(1, r), r // 2 - 1))[:n]
    return [(1,) * n] + [tuple(int(i in col) for col in cols) for i in range(1, r)]


def patched():
    out = greedy(9, 1)
    out[0] = (0,) * 8 + (1,)
    return out + [(0, 0) + row + (0,) for row in layers(4, 6)]


def missing(rows, pairs):
    return [
        (a, b, u, v)
        for a, b in pairs
        for u, v in BITS
        if all((row[a], row[b]) != (u, v) for row in rows)
    ]


def encode(rows, record):
    a, b, u, v = record
    return next(i for i, row in enumerate(rows) if (row[a], row[b]) == (u, v))


def recalls(old, new, pairs):
    """Compare the old encoder to the proposed decoder. Test both endpoints."""
    lost = []
    for a, b in pairs:
        for u, v in BITS:
            rec = a, b, u, v
            r = encode(old, rec)
            if r >= len(new) or (new[r][a], new[r][b]) != (u, v):
                lost.append(dict(receipt=rec, old=r, new=encode(new, rec)))
    return lost


def planned():
    """Five initial rows with three leaf patterns, then three extension rows."""
    supports = [(0, 1), (0, 2)] + [(0, 3), (0, 4), (1, 2)] * 2 + [(0, 3)]
    old = [tuple(int(i in pair) for pair in supports) for i in range(5)]
    return old + [(0, 0) + tuple(int(j // 3 != i) for j in range(7)) for i in range(3)]


def short_six():
    """Twelve reissued types. Columns 2 and 3 are untouched leaves."""
    cols = [
        "001101",
        "010101",
        "011001",
        "011010",
        "111000",
        "011100",
        "001011",
        "010011",
        "001110",
    ]
    return list(zip(*(map(int, c) for c in cols)))


def short_seven():
    """Eight reissued types. Three untouched leaves."""
    cols = [
        "0011011",
        "0101100",
        "0110100",
        "0110010",
        "0110001",
        "1110000",
        "0111000",
        "0010110",
        "0100101",
    ]
    return list(zip(*(map(int, c) for c in cols)))
