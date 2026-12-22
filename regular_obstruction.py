"""Integer-only verification of the regular obstruction in the supplementary note on cycles.
The arc upper bound uses a single test price. The diagonal lower
bound uses a prescribed partition and verifies every Hall constraint.
"""

from math import isqrt

if not __debug__:
    raise SystemExit("Run this checker without -O. It uses assertions.")

masks = [544, 33, 3, 196, 140, 536, 262, 70, 22, 472]
s = [10402, 1654, 10204, 3694, 2776, 4504, 3388, 634, 2470, 7486]
X = range(len(s))
A = {(i, j) for i in X for j in X if (masks[i] >> j) & 1}
U = {(i, j) for i in X for j in X if i != j and (i, j) not in A and (j, i) not in A}
assert all(i != j and (j, i) not in A for i, j in A)
assert not any((j, k) in A and (k, i) in A for i, j in A for k in X)
assert all(a % 3 == 1 and a > 1 for a in s)
assert all(sum(s[j] for j in X if (i, j) in A) + (s[i] - 1) // 3 == 15457 for i in X)
assert sum(s) == 47212


def mass(S):
    return sum(s[i] * s[j] for i, j in S)


def neigh(z, B):
    i, k = z
    return {
        (j, l)
        for j, l in B
        if (i, j) in A and (j, k) in A and (k, l) in A and (l, i) in A
    }


def arc_defect():
    small = {(5, 9)}
    large = {(k, l) for k, l in A if (9, k) in A and (l, 5) in A}
    assert large == {(6, 1), (7, 1), (8, 1)}
    a, b = mass(small), mass(large)
    # price 3/5 at small and 5/3 at large, 1 elsewhere, on both sides.
    return (6 * a - 10 * b) // 15


def diag_defect():
    # Pairs of blocks on the full set of ordered nonedges.
    left = [
        [(5, 6), (5, 8)],
        [(3, 8), (7, 8)],
        [(0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (1, 4)],
    ]
    right = [[(1, 3), (1, 9)], [(4, 6)], [(2, 5), (2, 9), (5, 7)]]

    def double(v):
        return v + [(j, i) for i, j in v]

    seen = set()
    upper = 0
    for a, b in zip(left, right):
        x, y = double(a), double(b)
        assert not seen.intersection(x + y) and len(set(x + y)) == len(x) + len(y)
        seen.update(x + y)
        p, q = mass(x), mass(y)
        assert p and q
        # For each row in x use demand q/p times its weight in y.
        # A transport saturating y, reversed and scaled, works for y.
        adj = [neigh(z, y) for z in x]
        for m in range(1, 1 << len(x)):
            js = [i for i in range(len(x)) if (m >> i) & 1]
            T = set().union(*(adj[i] for i in js))
            assert p * mass(T) >= q * mass(x[i] for i in js)
        upper += p + q - isqrt(4 * p * q)
    assert seen == U
    return upper


if __name__ == "__main__":
    d, e = arc_defect(), diag_defect()
    print("delta_A >=", d, "delta_U <=", e, "difference >=", d - e)
    assert d == 6328265 and e == 2246087 and d > e
