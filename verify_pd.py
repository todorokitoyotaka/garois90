"""Checks for PD.md: P(N) <= (k+13)/2 for every odd k >= 9.

    python3 -B verify_pd.py        standard library only

1. contractions of the 6-vertex core: exact combinatorics, any pendant numbers
2. the core and its 272 finite cases: a Krawczyk test in outward-rounded integer
   interval arithmetic; pd_centers.json only supplies starting points
3. scalar inequalities that bound the pendant numbers by (20,12): rationals
4. foldings of the labelled graph for k = 9, 11, 13, 15: integers"""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

import itertools
import json
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from pathlib import Path

H = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4), (2, 5), (4, 5)]


# --- 1. contractions: exact, any number of pendants -------------------------
def contract(tree, mask):
    lab = list(range(6))
    for b, (x, y) in enumerate(tree):
        if mask >> b & 1:
            lab = [lab[x] if z == lab[y] else z for z in lab]
    k = {}
    return tuple(k.setdefault(z, len(k)) for z in lab)


def flat(part, pair):
    """True if zero gap follows from Lemmas 1, 2 for all pendant numbers on
    `pair` and all extra copies of the edge joining the pair."""
    v = max(part)+1
    w = {}
    for x, y in H:
        a, b = sorted((part[x], part[y]))
        if a != b:
            w[a, b] = w.get((a, b), 0)+1
    load = {part[i] for i in pair}
    grow = tuple(sorted(part[i] for i in pair))
    if grow[0] != grow[1]:
        w.setdefault(grow, 0)                # present or not: see below
    if v <= 3:
        return True
    adj = {e for e, n in w.items() if n}
    if grow[0] != grow[1] and grow not in adj:
        return False                         # not needed: the pair is an edge of H
    non = [e for e in itertools.combinations(range(v), 2) if e not in adj]
    if v == 4:
        if non:
            return True                      # rank one, orthogonal, nonzero
        g = lambda a, b: w[tuple(sorted((a, b)))]
        for l in range(4):
            if l in load:
                continue
            for i, j in itertools.combinations([x for x in range(4) if x != l], 2):
                if g(i, j) >= g(i, l)+g(j, l):
                    return True              # contradicts (A1); il, jl never grow
        return False
    assert v == 5
    # nonzero vectors in the plane; nonadjacent = perpendicular
    side, comp = {}, {}
    for r in range(v):
        if r in side:
            continue
        side[r], comp[r], todo = 0, r, [r]
        while todo:
            x = todo.pop()
            for a, b in non:
                if x in (a, b):
                    y = a+b-x
                    if y not in side:
                        side[y], comp[y] = 1-side[x], r
                        todo.append(y)
                    elif side[y] == side[x]:
                        return True
    if any(comp[a] == comp[b] and side[a] != side[b] for a, b in adj):
        return True
    return sign_pattern(v, adj, non)


def sign_pattern(v, adj, non):
    """Pattern of PD.md Lemma 2: u0 || u1 on axis 1, u4 on axis 2, and the last
    two vectors both adjacent to 0 and 4, hence in the open quadrant."""
    for i, j, l, x, y in itertools.permutations(range(v)):
        e = lambda a, b: tuple(sorted((a, b)))
        if (e(i, j) in adj and {e(i, l), e(j, l), e(x, y)} <= set(non)
                and {e(i, x), e(i, y), e(l, x), e(l, y)} <= adj):
            return True
    return False


# --- 2. certified critical configurations -----------------------------------
P = 120                                      # endpoints are multiples of 2^-P


class I:
    """Closed interval [a, b]/2^P; every operation rounds outward."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        assert a <= b
        self.a, self.b = a, b

    @staticmethod
    def of(x):                               # int or float, enclosed exactly
        n, d = x.as_integer_ratio()
        return I((n << P)//d, -((-n << P)//d))

    def __add__(self, o):
        return I(self.a+o.a, self.b+o.b)

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, o):
        return I(self.a-o.b, self.b-o.a)

    def __mul__(self, o):
        v = (self.a*o.a, self.a*o.b, self.b*o.a, self.b*o.b)
        return I(min(v) >> P, -(-max(v) >> P))

    def inv(self):
        if self.a <= 0 <= self.b:
            raise ValueError("division by an interval containing 0")
        one = 1 << 2*P
        return I(one//self.b, -(-one//self.a))

    def sqrt(self):
        if self.a < 0:
            raise ValueError("square root of a negative number")
        return I(isqrt(self.a << P), isqrt(self.b << P)+1)


ZERO, ONE = I(0, 0), I(1 << P, 1 << P)


def isum(xs):
    t = ZERO
    for x in xs:
        t = t+x
    return t


def terms(w, s):
    return ([(i, j, I.of(w[e])) for e, (i, j) in enumerate(H)]
            + [(i, None, I.of(s[i])) for i in range(6) if s[i]])


def system(Y, T, dim, jacobian):
    """Enclosure of F_i = y_i - sum of weighted unit vectors, and of DF."""
    F = [[Y[i][c] for c in range(dim)] for i in range(6)]
    J = [[ONE if x == y else ZERO for y in range(6*dim)] for x in range(6*dim)] if jacobian else None
    for i, j, t in T:
        z = [Y[i][c]-Y[j][c] if j is not None else Y[i][c] for c in range(dim)]
        h = isum(x*x for x in z).sqrt().inv()
        n = [x*h for x in z]
        for c in range(dim):
            F[i][c] = F[i][c]-t*n[c]
            if j is not None:
                F[j][c] = F[j][c]+t*n[c]
            for e in range(dim if jacobian else 0):
                v = t*h*((ONE if c == e else ZERO)-n[c]*n[e])
                ends = [(i, 1)]+([(j, -1)] if j is not None else [])
                for (p, x), (q, y) in itertools.product(ends, repeat=2):
                    a = J[p*dim+c][q*dim+e]
                    J[p*dim+c][q*dim+e] = a-v if x == y else a+v
    return F, J


def float_inverse(m):
    """Approximate inverse; its errors cannot affect the validity of the test."""
    n = len(m)
    m = [r[:]+[float(i == j) for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(m[r][i]))
        m[i], m[p] = m[p], m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for r in range(n):
            if r != i:
                f = m[r][i]
                m[r] = [x-f*y for x, y in zip(m[r], m[i])]
    return [r[n:] for r in m]


def least_pivot(m):
    """Symmetric elimination; all pivots > 0 proves positive definiteness."""
    m, least = [r[:] for r in m], None
    for i in range(len(m)):
        if m[i][i].a <= 0:
            raise ValueError("pivot not positive")
        least = m[i][i].a if least is None else min(least, m[i][i].a)
        h = m[i][i].inv()
        for r in range(i+1, len(m)):
            for c in range(r, len(m)):
                m[r][c] = m[r][c]-m[i][r]*m[i][c]*h
                m[c][r] = m[r][c]
    return least/2**P


def certify(w, s, center, radius=2.0**-34):
    """Prove that the box around `center` contains an exact critical point Y,
    and that M(Y) >= 0 with kernel contained in the column space of Y.

    Vertex 2 is fixed on axis 1 (and vertex 4 in the 12-plane if dim = 3).
    The equations dropped with these coordinates follow from the others by
    rotation invariance, because y_21 (and y_42) are nonzero on the box."""
    dim, T = len(center[0]), terms(w, s)
    fixed = {(2, 1)} if dim == 2 else {(2, 1), (2, 2), (4, 2)}
    assert all(center[i][c] == 0 for i, c in fixed)
    var = [(i, c) for i in range(6) for c in range(dim) if (i, c) not in fixed]
    n, R = len(var), I(-I.of(radius).b, I.of(radius).b)
    mid = [[I.of(x) for x in r] for r in center]
    box = [[mid[i][c] if (i, c) in fixed else mid[i][c]+R for c in range(dim)] for i in range(6)]
    F, J0 = system(mid, T, dim, True)
    J = system(box, T, dim, True)[1]
    idx = [i*dim+c for i, c in var]
    A = float_inverse([[(J0[x][y].a+J0[x][y].b)/2**(P+1) for y in idx] for x in idx])
    A = [[I.of(x) for x in r] for r in A]
    f = [F[i][c] for i, c in var]
    for r in range(n):                       # Krawczyk: K(box) inside the box
        k = -isum(A[r][m]*f[m] for m in range(n))
        for c in range(n):
            e = isum(A[r][m]*J[idx[m]][idx[c]] for m in range(n))
            k = k+((ONE if r == c else ZERO)-e)*R
        if not R.a < k.a <= k.b < R.b:
            raise ValueError("Krawczyk test failed")
    box[2][0].inv()                          # raises if it may vanish
    if dim == 3:
        box[4][1].inv()
    M = [[ONE if i == j else ZERO for j in range(6)] for i in range(6)]
    for i, j, t in T:
        z = [box[i][c]-box[j][c] if j is not None else box[i][c] for c in range(dim)]
        h = t*isum(x*x for x in z).sqrt().inv()
        M[i][i] = M[i][i]-h
        if j is not None:
            M[j][j], M[i][j], M[j][i] = M[j][j]-h, M[i][j]+h, M[j][i]+h
    # MY = 0 exactly, so M + YY^T > 0 gives M > 0 on the complement of col(Y).
    G = [[M[i][j]+isum(box[i][c]*box[j][c] for c in range(dim)) for j in range(6)] for i in range(6)]
    return least_pivot(G), box


def positive(center):
    assert len(center) == 6 and all(len(r) == 3 for r in center)
    least, Y = certify([1]*9, [0]*6, center)
    # x x^T for the nine edges x must span Sym(3): their 6x6 Gram matrix is > 0.
    q = [[x[a]*x[b] for a in range(3) for b in range(a, 3)]
         for x in ([Y[i][c]-Y[j][c] for c in range(3)] for i, j in H)]
    span = least_pivot([[isum(r[a]*r[b] for r in q) for b in range(6)] for a in range(6)])
    print(f"core: positive gap proved, least pivots {least:.4f}, {span:.4f}")


def pendants(centers):
    cases = [(x, y) for x in range(21) for y in range(13) if x+y]
    assert set(centers) == {f"{x},{y}" for x, y in cases}
    assert all(len(c) == 6 and all(len(r) == 2 for r in c) for c in centers.values())  # planar
    least = min(certify([1]*9, [0, 0, x, 0, y, 0], centers[f"{x},{y}"])[0] for x, y in cases)
    print(f"{len(cases)} pendant cases: zero gap proved, least pivot {least:.4f}")


# --- 3. bounds on the pendant numbers ----------------------------------------
def check_bounds():
    # c copies of the outer edge weight g >= y/(1+5y), y > 1/2-x.
    for x, c in ((Q(1, 19), 1), (Q(1, 11), 2)):
        y = Q(1, 2)-x
        assert (c*y/(1+5*y)+2*x*y)*y > 3*x/2
    print("bounds: l25 < 19, l45 < 11, so pendants <= (20, 12)")


# --- 4. labelled graph --------------------------------------------------------
TREE = [(0, 1), (0, 2), (0, 3), (0, 4), (2, 5)]
PAIR = (2, 4)
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def check_fold(k):
    primes = PRIMES[:k]
    n = prod(primes)
    a = [n//q for q in primes]
    lab = [0, a[0], a[1], a[2], a[3], a[1]+a[4]]
    core = [(lab[x], lab[y]) for x, y in H]
    iso = [(lab[2]+a[i], lab[4]+a[i+1]) for i in range(5, k, 2)]
    edges = [((x+1) % n, (y+1) % n) for x, y in core+iso]
    assert len(edges) == (k+13)//2 and gcd(n, *itertools.chain(*edges)) == 1
    assert len({x for e in edges for x in e}) == k+1
    counts = {"contracted": 0, "extra edge": 0, "pendants": 0}
    for mask in range(1, 2**k):
        d = n//prod(q for i, q in enumerate(primes) if mask >> i & 1)
        c = [(x+1) % d for x in lab]
        part = contract(TREE, mask & 31)
        assert all((c[x] == c[y]) == (part[x] == part[y]) for x in range(6) for y in range(6))
        r2 = r4 = extra = 0
        outside = []
        for x, y in edges[9:]:
            x, y = x % d, y % d
            inx, iny = x == c[2], y == c[4]
            assert (x in c) == inx and (y in c) == iny
            outside += [z for z, t in ((x, inx), (y, iny)) if not t]
            extra += inx and iny
            r4 += iny and not inx
            r2 += inx and not iny
        assert len(set(outside)) == len(outside)
        if mask & 31:
            counts["contracted"] += 1         # flat for all pendants: part 1
        elif extra:
            counts["extra edge"] += 1         # PD.md Lemma 4
        else:
            assert r2+r4 > 0
            counts["pendants"] += 1           # parts 2 and 3
    print(f"k={k}, N={n}, p={len(edges)} (connected: {k+3})", counts)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("pd_centers.json").read_text())
    assert all(flat(contract(TREE, m), PAIR) for m in range(1, 32))
    print("contractions: 31 of 31 flat for all pendant numbers")
    check_bounds()
    positive(data["core"])
    pendants(data["pendants"])
    for k in (9, 11, 13, 15):
        check_fold(k)
