"""Exact verification by ternary labelled digraphs and orbit summation.

The data format extends the sixth-order certificates of Nakamoto Umaru
and of Peiwei Wu and Qian Peng. Their flag identifiers are retained.
The target and prior bounds in this file are independent parameters.
This verifier uses the standard library only.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, lcm
from pathlib import Path
import json
import sys
from array import array
from time import perf_counter


def check(ok, error="malformed input"):
    if not ok:
        raise ValueError(error)


def fraction(pair):
    x, y = pair
    check(type(x) is int and type(y) is int and y > 0)
    return Q(x, y)


# Internally the digits indexed by the highest endpoint are contiguous.
def idx(i, j):
    return j * (j - 1) // 2 + i


def digit(g, i, j):
    if i < j:
        return (g // 3 ** idx(i, j)) % 3
    if j < i:
        return (-(g // 3 ** idx(j, i))) % 3
    return 0


def field(x, i, j):
    if i < j:
        return x * 3 ** idx(i, j)
    return (-x % 3) * 3 ** idx(j, i)


def permute(g, p):
    return sum(
        field(digit(g, i, j), p[i], p[j]) for i, j in combinations(range(len(p)), 2)
    )


@lru_cache(None)
def bases(n):
    if n == 0:
        return (0,)
    return tuple(
        g + 3 ** idx(0, n - 1) * k for g in bases(n - 1) for k in columns(g, n - 1)
    )


def columns(g, n):
    for k, c in enumerate(product(range(3), repeat=n)):
        # Product changes its last entry fastest.
        a = c[::-1]
        if not any(
            a[i] == 2 and a[j] == 1 and digit(g, i, j) == 1
            for i in range(n)
            for j in range(n)
        ):
            yield k


def representatives():
    # Delete the last vertex. Induction provides all smaller unlabelled cases.
    # For the final step a bit vector records all labelled versions already seen.
    smaller = {min(permute(g, p) for p in permutations(range(5))) for g in bases(5)}
    check(len(smaller) == 317)
    seen = bytearray(3**15)
    maps = tuple(permutations(range(6)))
    look = []
    for k in (0, 5, 10):
        look.append([tuple(permute(g * 3**k, p) for p in maps) for g in range(3**5)])
    count = 0
    for a in sorted(smaller):
        A = look[0][a % 243]
        B = look[1][a // 243]
        half = tuple(x + y for x, y in zip(A, B))
        for k in columns(a, 5):
            g = a + 59049 * k
            if seen[g]:
                continue
            orbit = {x + y for x, y in zip(half, look[2][k])}
            check(len(orbit) > 0 and 720 % len(orbit) == 0)
            for z in orbit:
                check(not seen[z], "overlapping orbits")
                seen[z] = 1
            count += 1
            yield orbit
    check(count == 6583 and sum(seen) == 4168935, "incomplete graph count")


def decode(label, n):
    check(type(label) is int and label >= 0)
    ans = 0
    for i, j in combinations(range(n), 2):
        label, d = divmod(label, 4)
        check(d < 3, "digon")
        ans += field(d, i, j)
    check(label == 0)
    return ans


def ordered(f, k, n):
    return {permute(f, tuple(range(k)) + p) for p in permutations(range(k, n))}


def prepare(data):
    c = fraction(data["target"])
    b = fraction(data["prior"])
    alpha = fraction(data["alpha"])
    D = data["scale"]
    check(data["n"] == 6 and type(D) is int and D > 0)
    check(0 < c <= b < Q(1, 2) and 0 < alpha <= 1)
    den = lcm(c.denominator, b.denominator, alpha.denominator)
    for t in data["terms"]:
        r = fraction(t[4])
        den = lcm(
            den, (r * r).denominator, (2 * r * c).denominator, (2 * r).denominator
        )
    linear = defaultdict(lambda: defaultdict(int))
    squares = defaultdict(lambda: defaultdict(int))
    # A different conditional score is tabulated for each number of
    # active roots. The constant term is shared.
    for op, k, o, l, rt, labels, rows in data["terms"]:
        check(op in ("d", "i", "I", "c", "C", "S"))
        check(all(type(i) is int for i in (k, o, l)) and 0 <= o <= k <= l <= 5)
        r = fraction(rt)
        sq = op.isupper()
        depth = {"d": 1, "i": 1, "c": 2, "s": 0}[op.lower()]
        check((2 * l - k if sq else l) + depth == 6)
        check((0 < r <= 1) if depth == 2 else r == 0)
        check(labels and rows)
        if op == "d":
            check(k == o == 1)
        ids = [decode(f, l) for f in labels]
        root = ids[0] % 3 ** idx(0, k)
        if op.lower() in ("i", "c"):
            check(
                o > 0
                and any(
                    all(i == j or digit(root, i, j) == 1 for i in range(o))
                    for j in range(k)
                ),
                "no witness",
            )
        fields = [ordered(z, k, l) for z in ids]
        check(all(z % 3 ** idx(0, k) == root for z in ids), "inconsistent roots")
        check(sum(map(len, fields)) == len(set.union(*fields)))
        check(all(type(w) is int for row in rows for w in row))
        m = len(ids)
        if sq:
            check(all(row[0] > 0 and len(row) == 1 + m for row in rows))
            table = [
                [
                    sum(row[0] * row[i + 1] * row[j + 1] for row in rows)
                    for j in range(m)
                ]
                for i in range(m)
            ]
        else:
            check(len(rows) == 1 and len(rows[0]) == m)
            check(op == "d" or min(rows[0]) >= 0, "negative linear multiplier")
        # A pattern code uses only the digits tested by this record.
        left = tuple(range(l))
        right = tuple(range(k)) + tuple(range(l, 2 * l - k))
        inspected = set(combinations(left, 2))
        if sq:
            inspected.update(combinations(right, 2))
        mask = tuple(sorted(idx(i, j) for i, j in inspected))

        def add(code, v):
            if not v:
                return

            def put(term, q):
                z = den * q
                check(z.denominator == 1)
                linear[(mask, code)][term] += v * int(z)

            if op == "S":
                squares[mask][code] += v * den
            elif op == "d":
                put("a", -c)
                put("d", Q(1))
            elif op.lower() == "i":
                put("a", -c)
                put(("R", o), Q(1))
                put(("U", o), b)
            else:
                put("a", r * r - 2 * r * c)
                put(("T", o), 2 * r)
                put(("M", o), alpha)

        for i, L in enumerate(fields):
            if not sq:
                for x in L:
                    add(x, rows[0][i])
            else:
                for j, R in enumerate(fields):
                    if not table[i][j]:
                        continue
                    for y in R:
                        moved = permute(y, right) - root
                        for x in L:
                            add(x + moved, table[i][j])
    return D * den, linear, squares


def lookup(mask):
    return tuple(
        sum(((w // 3**i) % 3) * 3 ** (i + j) for i in range(5) if i + j in mask)
        for j in (0, 5, 10)
        for w in range(243)
    )


def statuses(v, s):
    common = True
    for i in range(s):
        e = v % 3
        v //= 3
        if e == 2:
            return 0
        if not e:
            common = False
    return 2 if common else 1


def tables(linear, squares):
    # For the local squares the first four or five positions contain
    # the two disjoint extra lists. The remaining digits are inputs.
    bymask = defaultdict(dict)
    for (m, w), d in linear.items():
        bymask[m][w] = d
    pre = [(lookup(m), t) for m, t in bymask.items()]
    pure = [(lookup(m), t) for m, t in squares.items()]
    check(all(max(m, default=-1) < 10 for m in bymask))
    lookup3 = [[statuses(v, k) for k in range(6)] for v in range(243)]
    P = {}
    for f in bases(5):
        low = f % 243
        mid = f // 243
        word4 = f // 729
        q = defaultdict(int)
        for F, t in pre:
            row = t.get(F[low] + F[243 + mid])
            if row:
                for k, v in row.items():
                    q[k] += v
        fixed = q["a"]
        for i in range(1, 5):
            if lookup3[word4][i] == 1:
                fixed += q["T", i]
        z = []
        for last in range(243):
            val = fixed + (q["d"] if last % 3 == 1 else 0)
            for i, s in enumerate(lookup3[last][1:], 1):
                if s == 1:
                    val += q["R", i]
                if s == 2:
                    val += q["U", i]
                if i <= 4 and s == 2 and lookup3[word4][i] == 2 and last < 81:
                    val += q["M", i]
            z.append(val)
        P[f] = z
    return P, pure


def verify(data, expected=None, log=True):
    den, linear, squares = prepare(data)
    P, pure = tables(linear, squares)
    best = None
    cnt = 0
    for orbit in representatives():
        total = 0
        for w in orbit:
            f, u = divmod(w, 59049)
            val = P[u][f]
            x = u % 243
            y = u // 243
            for lut, table in pure:
                val += table.get(lut[x] + lut[243 + y] + lut[486 + f], 0)
            total += val
        check(total < 0, "a nonnegative orbit")
        v = Q(total, len(orbit) * den)
        if best is None or v > best:
            best = v
        cnt += 1
    if expected is not None:
        check(best == expected, "wrong maximum")
    if log:
        print("All", cnt, "orbits negative. Largest", best)
    return best


# Extension records for the seven-position score.


def from_bits(g, k):
    check(type(g) is int and 0 <= g < 4**k)
    v = 0
    for i in range(k):
        g, s = divmod(g, 4)
        check(s != 3)
        v += 3**i * s
    return v


def add_extra(data, P, den):
    c, b, h = (fraction(data[k]) for k in ("target", "prior", "alpha"))
    scale = data["scale"]
    factor = data["unit"]
    check(type(factor) is int and factor > 0)
    q = den * factor**2
    tab = defaultdict(lambda: defaultdict(int))
    for f in data["cuts"]:
        name = f["kind"]
        check(name in ["constant", "condition", "flex", "simple"])
        k = 5 if name == "simple" else 4
        root = from_bits(f["g"], k * (k - 1) // 2)
        check(root in bases(k))
        sets = f["U"]
        check(len(sets) > 0 and all(type(x) is int and 0 < x < (1 << k) for x in sets))
        active = [[i for i in range(k) if m >> i & 1] for m in sets]
        weight = f["weight"]
        check(type(weight) is int and weight >= 0)
        check(
            any(
                all(i == j or digit(root, i, j) == 1 for i in S)
                for S in active
                for j in range(k)
            ),
            "missing witness",
        )
        table = []
        for j in range(3**k):
            e = [j // 3**i % 3 for i in range(k)]
            common = any(all(e[i] == 1 for i in S) for S in active)
            back = all(any(e[i] == 2 for i in S) for S in active)
            check(not (common and back))
            table.append((int(common), int(not common and not back)))
        if name == "simple":
            for a, (u, r) in enumerate(table):
                val = (r + b * u - c) * q * weight / scale
                check(val.denominator == 1)
                tab[root][a] += int(val)
            continue
        vals = [0] * 81
        if name == "flex":
            for a, j in f["coeff"].items():
                check(type(j) is int and j >= 0)
                vals[from_bits(int(a), 4)] = Q(j, factor)
        if name == "constant":
            t = f["r"]
            check(type(t) is int and t >= 0)
            vals = [Q(t, factor)] * 81
        for w in bases(5):
            if w % 729 != root:
                continue
            i = w // 729
            if name == "condition" and i != from_bits(f["match"], 4):
                continue
            for a, (u, r) in enumerate(table):
                if name == "condition":
                    v = (r + b * u - c) * q * weight / scale
                    bval = v
                else:
                    bval = vals[i] * (vals[a] + 2 * r - 2 * c) * q * weight / scale
                    v = bval + h * u * table[i][0] * q * weight / scale
                check(bval.denominator == v.denominator == 1)
                tab[w][a] += int(v)
                tab[w][a + 81] += int(bval)
                tab[w][a + 162] += int(bval)
    mult = factor**2
    for u, extra in tab.items():
        for i, v in extra.items():
            P[u][i] = P[u][i] * mult + v
    return tab, mult


# Verification by deleting each of the seven positions.
def base_scores(data):
    den, linear, squares = prepare(data)
    P, pure = tables(linear, squares)
    tab, mult = add_extra(data, P, den)
    for orbit in representatives():
        total = 0
        for w in orbit:
            f, u = divmod(w, 59049)
            x = u % 243
            y = u // 243
            val = sum(
                table.get(lut[x] + lut[243 + y] + lut[486 + f], 0)
                for lut, table in pure
            )
            if u in tab and f in tab[u]:
                total += val * mult + P[u][f]
            else:
                total += (val + P[u][f]) * mult
        yield orbit, Q(total, len(orbit) * den * mult)


def six(data):
    # A lookup entry gives the index of the representative and
    # the relabelling from the current vertex order to that one.
    rows = data["seven"]
    check(len(rows) == 6583)
    first = {w: i for i, (w, _, _) in enumerate(rows)}
    check(len(first) == 6583)
    rank = len(rows[0][2][0])
    for w, b, D in rows:
        check(type(w) is int and 0 <= w < 3**15)
        check(len(b) == len(D) == 6 and all(type(z) is int for z in b))
        check(all(len(x) == rank and all(type(z) is int for z in x) for x in D))
    tab = array("i", [-1]) * (3**15)
    perms = list(permutations(range(6)))
    inv = [tuple(p.index(i) for i in range(6)) for p in perms]
    maps = [
        [tuple(permute(g * 3**k, p) for p in perms) for g in range(243)]
        for k in (0, 5, 10)
    ]
    value = [None] * len(rows)
    orbit_sizes = [0] * len(rows)
    for o, score in base_scores(data):
        copy = [a for a in o if a in first]
        check(len(copy) == 1, "representative missing or repeated")
        v = copy[0]
        g = first[v]
        value[g] = score
        orbit_sizes[g] = len(o)
        _, b, D = rows[g]
        # Require the pointed features to be invariant under stabilizers.
        u = maps[0][v % 243]
        w = maps[1][v // 243 % 243]
        r = maps[2][v // 59049]
        for k, (l, m, n) in enumerate(zip(u, w, r)):
            h = l + m + n
            if h == v:
                check(
                    all(b[i] == b[j] and D[i] == D[j] for i, j in enumerate(inv[k])),
                    "pointed feature is not invariant",
                )
            tab[h] = g * 720 + k
        check(all(tab[z] // 720 == g for z in o))
    check(None not in value)
    return tab, inv, value, orbit_sizes


def verify_seven(data):
    tick = perf_counter()
    table, inv, base, orbit_sizes = six(data)
    rows = data["seven"]
    fac = data["seven_unit"]
    check(type(fac) is int and fac > 0)
    c = fraction(data["target"])
    den = lcm(c.denominator * fac**2, *(x.denominator for x in base))
    unit = den // (fac**2)
    score = [
        6 * int(den * v) - 6 * int(unit * c) * sum(r[1]) for r, v in zip(rows, base)
    ]
    lin = [[6 * unit * z for z in b] for _, b, _ in rows]
    gram = [a for _, _, D in rows for a in D]
    rank = len(gram[0])

    @lru_cache(None)
    def dot(i, j):
        return 2 * unit * sum(u * v for u, v in zip(gram[i], gram[j]))

    print(
        "six classes",
        len(base),
        "rank",
        rank,
        "max base",
        float(max(base)),
        "seconds",
        round(perf_counter() - tick, 1),
        flush=True,
    )
    # Restrict by deleting each of the old vertices and retaining the
    # others in increasing order. The added seventh vertex stays last.
    rest = [tuple(j for j in range(6) if i != j) for i in range(6)]
    labels = [tuple((t // 3**j) % 3 for j in range(6)) for t in range(729)]
    tails = [
        [59049 * sum(3**j * a[i] for j, i in enumerate(r)) for a in labels]
        for r in rest
    ]
    src = [sum((x == 2) << i for i, x in enumerate(a)) for a in labels]
    tgt = [sum((x == 1) << i for i, x in enumerate(a)) for a in labels]
    best = None
    arg = None
    total = 0
    full = 0
    checked = 0
    for g, (w, _, _) in enumerate(rows):
        if g and g % 1000 == 0:
            print(g, checked, round(perf_counter() - tick, 1), flush=True)
        arcs = [sum((digit(w, i, j) == 1) << j for j in range(6)) for i in range(6)]
        bad = [0] * 64
        for m in range(1, 64):
            bad[m] = bad[m & (m - 1)] | arcs[(m & -m).bit_length() - 1]
        words = [
            sum(
                3 ** idx(k, j) * digit(w, r[k], r[j])
                for j in range(5)
                for k in range(j)
            )
            for r in rest
        ]
        inside = [
            tuple(k for k, j in enumerate(rest[i]) if digit(w, j, i) == 1)
            for i in range(6)
        ]
        copies = 0
        for t, a in enumerate(labels):
            # A forbidden triangle through the new point has a path from
            # an old position receiving from it to one sending back to it.
            if bad[src[t]] & tgt[t]:
                continue
            copies += 1
            lookup = []
            for i in range(6):
                entry = table[words[i] + tails[i][t]]
                check(entry >= 0)
                if entry < 720 * g:
                    break
                lookup.append(entry)
            if len(lookup) < 6:
                continue
            # Each seven-class survives for a deletion giving a least
            # six-index. Checking all ties avoids a seventh canonicalizer.
            checked += 1
            ix = []
            val = score[g] + sum(lin[g][j] for j in range(6) if a[j] == 1)
            for i, key in enumerate(lookup):
                h, k = divmod(key, 720)
                p = inv[k]
                val += score[h] + sum(lin[h][p[j]] for j in inside[i])
                if a[i] == 2:
                    val += lin[h][p[5]]
                if rank:
                    ix.append([6 * h + j for j in p])
            if rank:
                ix.append(list(range(6 * g, 6 * g + 6)))
                for i in range(6):
                    for j in range(i + 1, 7):
                        val += dot(ix[i][j - 1], ix[j][i])
            if best is None or val > best:
                best = val
                arg = (g, t)
        total += copies
        full += copies * orbit_sizes[g]
    check(total == 2171942 and full == 1362083785, "extension count")
    value = Q(best, 42 * den)
    print(
        "target",
        c,
        "extensions",
        total,
        "labelled",
        full,
        "retained",
        checked,
        "max",
        value,
        float(value),
        "at",
        arg,
        "seconds",
        round(perf_counter() - tick, 1),
        flush=True,
    )
    check(value < 0, "nonnegative maximum")
    return value


def main(mode):
    if mode not in ("six", "seven"):
        raise SystemExit("Choose six or seven")
    data = json.loads(Path(__file__).with_name(mode + ".json").read_bytes())
    goal = Q(211, 625) if mode == "six" else Q(337549, 1000000)
    check(fraction(data["target"]) == goal)
    check(fraction(data["prior"]) == Q(3377, 10000))
    check(fraction(data["alpha"]) == Q(250, 671))
    if mode == "six":
        check("cuts" not in data and "seven" not in data)
        best = verify(data)
        check(
            best
            == Q(
                -8722623121837018506310752634991,
                2927831497113600000000000000000000000000000,
            ),
            "six maximum",
        )
    else:
        check(len(data["cuts"]) == 134 and len(data["seven"][0][2][0]) == 240)
        best = verify_seven(data)
        check(
            best
            == Q(
                -297560038707139270604122167006157,
                42697542666240000000000000000000000000000000,
            ),
            "seven maximum",
        )
    print("Verified", mode, "at", goal)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Choose six or seven")
    main(sys.argv[1])
