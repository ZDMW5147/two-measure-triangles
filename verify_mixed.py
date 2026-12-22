"""Verify a two-measure moment separation by finite integer arithmetic.
Only the standard library is used. The constants 3377/10000 (a prior
bound) and 5/2 (the previous energy bound) are mathematical inputs.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import json
import sys


def check(test, reason="bad record"):
    if not test:
        raise ValueError(reason)


def edges(n):
    return n * (n - 1) // 2


@lru_cache(None)
def pairs(n):
    return tuple((i, j) for j in range(n) for i in range(j))


def sign(g, i, j):
    if i == j:
        return 0
    return g[edges(j) + i] if i < j else -g[edges(i) + j]


@lru_cache(None)
def ok(n, g):
    if len(g) != edges(n):
        return False
    return not any(
        sign(g, i, j) == sign(g, j, k) == sign(g, k, i) != 0
        for i, j, k in combinations(range(n), 3)
    )


def pattern(c, g):
    check(len(c) <= 5 and all(type(t) is int and t in (0, 1) for t in c))
    check(all(type(t) is int and t in (-1, 0, 1) for t in g))
    check(ok(len(c), tuple(g)))
    return tuple(c), tuple(g)


@lru_cache(None)
def images(n):
    return tuple(
        (
            p,
            tuple(
                (edges(max(i, j)) + min(i, j), 1 if i < j else -1)
                for a, b in pairs(n)
                for i, j in [(p[a], p[b])]
            ),
        )
        for p in permutations(range(n))
    )


def classes():
    # Every labelled colored pattern is keyed by its first encounter.
    # All copies have exactly the same integral. They are not averaged.
    obj = {}
    names = []

    def lookup(c, g):
        if (c, g) in obj:
            return obj[c, g]
        k = len(names)
        names.append((c, g))
        for p, fields in images(len(c)):
            u = tuple(c[i] for i in p)
            e = tuple(g[j] * s for j, s in fields)
            obj[u, e] = k
        return k

    return lookup, names


@lru_cache(None)
def fresh(k, g):
    return [e for e in product((-1, 0, 1), repeat=k) if ok(k + 1, g + e)]


def merge(k, f, g, a, s, b, t):
    # Join a and b disjoint fresh groups over a common list of k roots.
    # Their mutual pairs are free subject only to no directed triangle.
    m = len(a)
    n = len(b)
    left = f + a + b
    old = g + s
    for e in product((-1, 0, 1), repeat=m * n):
        h = old
        for j in range(n):
            q = j * k + edges(j)
            h += t[q : q + k] + e[m * j : m * j + m] + t[q + k : q + k + j]
        if ok(k + m + n, h):
            yield left, h


def verify(data, detail=False):
    b = Q(data["b"])
    K = Q(data["K"])
    X = Q(data["xhi"])
    d = 1 - b
    check(Q(3377, 10000) <= b < Q(1, 2) and Q(5, 2) < K < 3)
    check(X >= K * (b + (K - d) / (1 + d)) / d, "upper bound for total x mass")
    den = lcm(*(r.denominator for r in [b, 1 / b, d, K, X, Q(5, 2)]))

    def I(x):
        z = x * den
        check(z == int(z))
        return int(z)

    ib = I(b)
    id0 = I(d)
    lookup, names = classes()
    sums = Counter()
    units = {
        "Xlo": (-1 / b, 1, 0),
        "Xhi": (X, -1, 0),
        "Plo": (Q(-5, 2), 0, 1),
        "Phi": (K, 0, -1),
    }
    for c, g, op, z in data["linear"]:
        c, g = pattern(c, g)
        k = len(c)
        check(k <= 4 and type(z) is int)
        if type(op) is list:
            key, sgn, S = op
            check(
                key == "set"
                and sgn in (-1, 1)
                and S
                and all(type(i) is int and 0 <= i < k for i in S)
            )
            check(
                any(
                    (sgn == 1 or c[j])
                    and all(i == j or sign(g, i, j) == sgn for i in S)
                    for j in range(k)
                ),
                "no witness",
            )
            term = -den if sgn == 1 else -id0
        elif op in units:
            key = "scale"
            term, xx, pp = [I(v) for v in units[op]]
        else:
            key = op[:-1]
            i = int(op[-1])
            check(0 <= i < k and key in ["load", "rev", "bal", "cut", "F"])
            if key == "rev":
                check(c[i])
            term = {"load": -den, "rev": -id0, "bal": 0, "cut": -id0, "F": -den}[key]
        check(z >= 0 or key == "bal" or (key == "load" and c[i]), "negative multiplier")
        sums[lookup(c, g)] += term * z
        for e in fresh(k, g):
            if key == "scale":
                x, p = xx, pp
            elif key == "set":
                cost = (
                    0
                    if any(e[i] == -sgn for i in S)
                    else ib
                    if all(e[i] == sgn for i in S)
                    else den
                )
                x, p = (cost, 0) if sgn == 1 else (0, cost)
            elif key == "load":
                x, p = den * (e[i] == 1), 0
            elif key == "rev":
                x, p = 0, den * (e[i] == -1)
            elif key == "bal":
                x, p = -den * (e[i] == 0), den * (e[i] == -1)
            elif key == "cut":
                x, p = 0, den * (e[i] == 0) + ib * (e[i] == -1)
            else:
                x, p = den * (e[i] == 0) + ib * (e[i] == 1), 0
            if x:
                sums[lookup(c + (0,), g + e)] += x * z
            if p:
                sums[lookup(c + (1,), g + e)] += p * z
    for c, g, L, B in data["squares"]:
        c, g = pattern(c, g)
        k = len(c)
        check(all(len(r) == len(L) and all(type(z) is int for z in r) for r in B))
        q = []
        for a, s in L:
            check(k + 2 * len(a) <= 5)
            pattern(c + tuple(a), g + tuple(s))
            q.append((tuple(a), tuple(s)))
        vectors = list(zip(*B))
        for i, (a, s) in enumerate(q):
            for j, (u, t) in enumerate(q[: i + 1]):
                h = (
                    den
                    * (1 if i == j else 2)
                    * sum(r * v for r, v in zip(vectors[i], vectors[j]))
                )
                if h:
                    for w in merge(k, c, g, a, s, u, t):
                        sums[lookup(*w)] += h
    base = sums[lookup((), ())]
    top = max(sums.values())
    print(
        "K",
        K,
        "linear",
        len(data["linear"]),
        "square blocks",
        len(data["squares"]),
        "covered",
        len(names),
        "constant",
        base,
        "largest",
        top,
        "unit",
        den,
        flush=True,
    )
    if detail:
        for k in range(6):
            a = [sums[j] for j, (c, g) in enumerate(names) if len(c) == k]
            print("order", k, len(a), max(a, default=0))
        for j, x in sums.most_common(5):
            print(x, names[j])
    # Unused moments have coefficient zero. The empty moment equals one.
    check(base < 0 and top <= 0, "failed sign check")
    return base, top


if __name__ == "__main__":
    d = json.loads(Path(__file__).with_name("mixed.json").read_text(encoding="utf8"))
    if (d["K"], d["b"], d["xhi"]) != ("671/250", "3377/10000", "13/2"):
        raise ValueError("wrong parameters")
    verify(d, True)
