"""Exact checks for P(N) <= ceil(k/2)+7 (see PN.md). Integers and rationals only."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


# --- 1. shape criterion: squared distances 1/(A_i A_j), Cayley-Menger -------
def det(m):
    m, d = [list(map(Q, r)) for r in m], Q(1)
    for i in range(len(m)):
        p = next((r for r in range(i, len(m)) if m[r][i]), None)
        if p is None:
            return Q(0)
        if p != i:
            m[i], m[p], d = m[p], m[i], -d
        d *= m[i][i]
        for r in range(i+1, len(m)):
            f = m[r][i]/m[i][i]
            m[r] = [x-f*y for x, y in zip(m[r], m[i])]
    return d


def check_shape():
    # Clearing denominators gives a polynomial identity of degree <= 6 in each
    # A_i, so agreement on a grid of 7 values per variable proves it.
    # Both sides are symmetric, hence sorted tuples suffice.
    count = 0
    for A in product(range(1, 8), repeat=4):
        if list(A) != sorted(A):
            continue
        D = [[Q(0) if i == j else Q(1, A[i]*A[j]) for j in range(4)] for i in range(4)]
        cm = det([[0, 1, 1, 1, 1]]+[[1]+r for r in D])
        assert cm == Q(sum(A)**2-3*sum(a*a for a in A), prod(A)**2)
        # squared distance of each point from the weighted barycentre
        a, T = A, sum(A)
        E = [[Q(0) if i == j else Q(T*T, a[i]**2*a[j]**2) for j in range(4)] for i in range(4)]
        for i in range(4):
            direct = (sum(Q(a[j], T)*E[i][j] for j in range(4))
                      - sum(Q(a[j]*a[l], T*T)*E[j][l] for j, l in combinations(range(4), 2)))
            R = sum(Q(1, x) for x in a)
            e2 = sum(Q(1, a[j]*a[l]) for j, l in combinations(range(4), 2))
            assert direct == Q(T, a[i]**2)*(R-Q(1, a[i]))-e2
        count += 1
    print(f"shape identities: {count} grid points")


# --- 2. two-variable system for pendants (s0,s1,0,0) ------------------------
# s0 = (1-a)|y0|, |y0|^2 = (b+2)(2b+1-a^2)/(a^2 b), and symmetrically for s1.
def imul(x, y):
    v = [p*q for p in x for q in y]
    return min(v), max(v)


def iadd(*xs):
    return sum(x[0] for x in xs), sum(x[1] for x in xs)


def sq(x):                                   # nonnegative intervals only
    return x[0]**2, x[1]**2


def scale(c, x):
    return (c*x[0], c*x[1]) if c >= 0 else (c*x[1], c*x[0])


def const(c):
    return Q(c), Q(c)


def g(a, b, s):
    """Interval of (1-a)^2(b+2)(2b+1-a^2) - s^2 a^2 b. Zero iff equation holds."""
    left = imul(imul(sq((1-a[1], 1-a[0])), iadd(b, const(2))),
                iadd(scale(2, b), const(1), scale(-1, sq(a))))
    return iadd(left, scale(-s*s, imul(sq(a), b)))


def omega(a, b):
    """Shape is a nondegenerate tetrahedron iff this is < 0."""
    A, B = sq(a), sq(b)
    return iadd(sq(A), sq(B), scale(-1, imul(A, B)), scale(-2, A), scale(-2, B), const(1))


def check_barycentre():
    for a, b in product([Q(i, 9) for i in range(1, 9)], repeat=2):
        al = (a, b, Q(1), Q(1))
        S, R = sum(al), sum(1/x for x in al)
        e2 = sum(1/(x*y) for x, y in combinations(al, 2))
        assert S/a**2*(R-1/a)-e2 == (b+2)*(2*b+1-a*a)/(a*a*b)
        A = [x*x for x in al]
        assert 3*sum(x*x for x in A)-sum(A)**2 == 2*omega((a, a), (b, b))[0]


def check_positive():
    # Poincare-Miranda on a small box inside Omega, for (s0,s1) = (3,2).
    a, b = (Q(490, 1000), Q(496, 1000)), (Q(587, 1000), Q(593, 1000))
    assert omega(a, b)[1] < 0

    def pieces(x, n=40):
        h = (x[1]-x[0])/n
        return [(x[0]+i*h, x[0]+(i+1)*h) for i in range(n)]
    for y in pieces(b):
        assert g((a[0], a[0]), y, 3)[0] > 0 > g((a[1], a[1]), y, 3)[1]
    for x in pieces(a):
        assert g((b[0], b[0]), x, 2)[0] > 0 > g((b[1], b[1]), x, 2)[1]
    print("(3,2,0,0): positive gap certified")


def check_flat(s0, s1):
    """No point of Omega in (0,1]^2 has pendant numbers >= s0 and >= s1."""
    # Corner a <= 1/8 (and symmetrically b): in Omega 1-b < sqrt(3) a, so
    # (1-b)^2(a+2)(2a+1-b^2) < 3(2+sqrt3)(a+2)a^3 < 4 b^2 a, i.e. s1 < 2.
    e, r3 = Q(1, 8), Q(7, 4)                 # 7/4 > sqrt(3)
    assert r3**2 > 3 and s0 >= 2 and s1 >= 2
    assert 3*(2+r3)*(e+2)*e*e < 4*(1-r3*e)**2
    stack, boxes = [((Q(0), Q(1)), (Q(0), Q(1)))], 0
    while stack:
        a, b = stack.pop()
        boxes += 1
        assert boxes < 20000
        if a[1] <= e or b[1] <= e:
            continue
        # g < 0 on the box means the pendant number is below s there.
        if omega(a, b)[0] >= 0 or g(a, b, s0)[1] < 0 or g(b, a, s1)[1] < 0:
            continue
        if a[1]-a[0] >= b[1]-b[0]:
            m = (a[0]+a[1])/2
            stack += [((a[0], m), b), ((m, a[1]), b)]
        else:
            m = (b[0]+b[1])/2
            stack += [(a, (b[0], m)), (a, (m, b[1]))]
    print(f"s0>={s0}, s1>={s1}: zero gap certified, {boxes} boxes")


# --- 3. foldings of the labelled graph --------------------------------------
def example(k):
    primes = PRIMES[:k]
    n = prod(primes)
    a = [n//q for q in primes]
    core, c1 = [0, *a[:3]], a[0]
    edges = list(combinations(core, 2))
    edges += [(0, c1+x) for x in a[3:6]] + [(c1, x) for x in a[6:8]]
    rest = a[8:]
    if len(rest) % 2:                        # odd k: one edge uses one prime twice
        x = rest.pop()
        edges.append((x, c1+x))
    edges += [(rest[i], c1+rest[i+1]) for i in range(0, len(rest), 2)]
    edges = [((x+1) % n, (y+1) % n) for x, y in edges]
    return n, primes, [x+1 for x in core], edges


def classify(core, edges, d):
    core = list(dict.fromkeys(x % d for x in core))
    w, nb, load = Counter(), {}, Counter()
    for x, y in edges:
        x, y = x % d, y % d
        if x != y:
            w[frozenset((x, y))] += 1
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    assert all(len(nb[v]) == 1 for v in nb if v not in core)
    if len(core) < 4:
        return "core <= 3"
    for v in nb:
        if v not in core:
            u, = nb[v]
            load[u] += w[frozenset((u, v))]
    assert all(w[frozenset(e)] == 1 for e in combinations(core, 2) if e != (core[0], core[1]))
    assert load[core[2]] == load[core[3]] == 0
    if w[frozenset(core[:2])] >= 2:
        return "01 multiple"
    s = load[core[0]], load[core[1]]
    if s == (3, 2):
        return "positive"
    assert (s[0] >= 4 and s[1] >= 2) or (s[0] >= 3 and s[1] >= 3)
    return "pendant added"


def check_fold(k):
    n, primes, core, edges = example(k)
    labels = {x for e in edges for x in e}
    assert gcd(n, *labels) == 1 and len({frozenset(e) for e in edges}) == len(edges)
    assert all(x != y for x, y in edges) and len(edges) == (k+1)//2+7
    assert classify(core, edges, n) == "positive"
    divisors = [1]
    for q in primes:
        divisors += [d*q for d in divisors]
    cases = Counter(classify(core, edges, d) for d in divisors if d != n)
    assert "positive" not in cases and sum(cases.values()) == 2**k-1
    print(f"k={k}, N={n}, p={len(edges)} (connected: {k+3})", dict(cases))


if __name__ == "__main__":
    check_shape()
    check_barycentre()
    check_positive()
    check_flat(4, 2)
    check_flat(3, 3)
    for k in range(10, 16):
        check_fold(k)
