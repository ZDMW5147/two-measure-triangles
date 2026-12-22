"""Direct audit of a fixed two-colour certificate by labelled evaluation.

Generate every oriented graph on at most five positions. At a labelled
word, split off the last position for the linear term. For squares
read the two disjoint fresh groups separately. No list of representatives
and no precomputed cross-pair expansions are used.
"""

from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from pathlib import Path
import json, sys

B = 3377
C = 10000
D = B * C
S = C - B


def require(p):
    if not p:
        raise ValueError("invalid certificate")


def width(k):
    return k * (k - 1) // 2


def decode(k, g):
    a = [[0] * k for _ in range(k)]
    for j in range(k):
        for i in range(j):
            a[i][j] = g[width(j) + i]
            a[j][i] = -a[i][j]
    return a


def triangle(a):
    return any(
        a[i][j] == a[j][k] == a[k][i] != 0 for i, j, k in combinations(range(len(a)), 3)
    )


def validate(c, g):
    require(len(c) <= 5 and len(g) == width(len(c)))
    require(all(type(x) is int and x in (0, 1) for x in c))
    require(all(type(x) is int and x in (-1, 0, 1) for x in g))
    require(not triangle(decode(len(c), g)))
    return (tuple(c), tuple(g))


def entries(table):
    base = Counter()
    extra = defaultdict(list)
    # Nonconstant coefficients specified with the edge from old to new.
    one = D
    prior = B * B
    remain = S * B
    const = {
        "Xlo": (-C * C, D, 0),
        "Xhi": (13 * D // 2, -D, 0),
        "Phi": (671 * D // 250, 0, -D),
        "Plo": (-5 * D // 2, 0, D),
    }

    def split(c, g, rule, w):
        n = len(c)
        if isinstance(rule, list):
            tag, d, T = rule
            require(tag == "set" and type(d) is int and abs(d) == 1 and w >= 0 and T)
            require(all(type(i) is int and 0 <= i < n for i in T))
            a = decode(n, g)
            require(
                any(
                    (d > 0 or c[h]) and all(j == h or a[j][h] == d for j in T)
                    for h in range(n)
                )
            )

            def cone(t, e):
                if t != (d < 0):
                    return 0
                signs = [e[i] * d for i in T]
                return (0, one, prior)[min(signs) + 1]

            return -one if d > 0 else -remain, cone
        if rule in const:
            require(w >= 0)
            z, x, p = const[rule]
            return z, lambda t, e: (x, p)[t]
        op = rule[:-1]
        j = int(rule[-1])
        require(0 <= j < n)
        if op == "bal":
            return 0, lambda t, e: (e[j] == -1) * one if t else -(e[j] == 0) * one
        if op == "load":
            require(w >= 0 or c[j])
            return -one, lambda t, e: one if not t and e[j] == 1 else 0
        require(w >= 0)
        if op == "F":
            return -one, lambda t, e: (0, one, prior)[e[j] + 1] if not t else 0
        if op == "rev":
            require(c[j])
            return -remain, lambda t, e: one if t and e[j] == -1 else 0
        require(op == "cut")
        return -remain, lambda t, e: (prior, one, 0)[e[j] + 1] if t else 0

    for c, g, rule, w in table:
        key = validate(c, g)
        require(len(c) < 5 and type(w) is int)
        term, fn = split(c, g, rule, w)
        base[key] += term * w
        extra[key].append((w, fn))
    return base, extra


def grams(table):
    blocks = defaultdict(Counter)
    sizes = set()
    for c, g, F, R in table:
        key = validate(c, g)
        features = []
        for h, u in F:
            require(len(c) + 2 * len(h) <= 5)
            validate(c + h, g + u)
            features.append((tuple(h), tuple(u)))
        for row in R:
            require(len(row) == len(F) and all(type(v) is int for v in row))
            for a, f in enumerate(features):
                for b, l in enumerate(features):
                    sizes.add((len(c), len(f[0]), len(l[0])))
                    blocks[key][f, l] += D * row[a] * row[b]
    splits = [[p for p in sizes if sum(p) == n] for n in range(6)]
    return blocks, splits


def groups(n):
    seen = set()
    P = list(permutations(range(n)))
    for g in product((0, 1, -1), repeat=width(n)):
        if g in seen:
            continue
        a = decode(n, g)
        if triangle(a):
            continue
        orbit = {p: tuple(a[p[i]][p[j]] for j in range(n) for i in range(j)) for p in P}
        seen.update(orbit.values())
        marked = set()
        for c in product((0, 1), repeat=n):
            if c in marked:
                continue
            full = {(tuple(c[i] for i in p), e) for p, e in orbit.items()}
            marked.update(t for t, u in full if u == g)
            yield full


def verify(d):
    require([d["b"], d["K"], d["xhi"]] == ["3377/10000", "671/250", "13/2"])
    # X <= K*(b+(K-s)/(1+s))/s
    require(
        2 * 671 * (B * (C + S) + C * (671 * (C // 250) - S)) <= 13 * 250 * S * (C + S)
    )
    base, extra = entries(d["linear"])
    blocks, splits = grams(d["squares"])

    def value(c, g):
        n = len(c)
        a = base.get((c, g), 0)
        if n:
            p = width(n - 1)
            additions = extra.get((c[:-1], g[:p]))
            if additions:
                t, e = c[-1], g[p:]
                a += sum(w * f(t, e) for w, f in additions)
        for k, l, r in splits[n]:
            words = blocks.get((c[:k], g[: width(k)]))
            if not words:
                continue
            first = (c[k : k + l], g[width(k) : width(k + l)])
            second = (
                c[k + l :],
                tuple(
                    g[width(j) + i]
                    for j in range(k + l, n)
                    for i in range(j)
                    if i < k or i >= k + l
                ),
            )
            a += words.get((first, second), 0)
        return a

    for n in range(6):
        total = count = 0
        best = None
        for orbit in groups(n):
            total += len(orbit)
            count += 1
            s = sum(value(*h) for h in orbit)
            if s > 0 or (n == 0 and s == 0):
                raise ValueError((s, min(orbit)))
            best = s if best is None else max(best, s)
        require(count == [1, 2, 7, 40, 426, 8992][n])
        print(n, "labelled", total, "classes", count, "maximum", best, flush=True)
    print("PASS")


if __name__ == "__main__":
    d = json.loads(Path(__file__).with_name("mixed.json").read_text(encoding="utf8"))
    if (d["K"], d["b"], d["xhi"]) != ("671/250", "3377/10000", "13/2"):
        raise ValueError("wrong parameters")
    verify(d)
