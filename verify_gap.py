"""Exact restriction checks plus reproducible floating-point experiments."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import cos, gcd, isqrt, pi, sin, sqrt, tan
from random import Random

from verify_dimensions import pi_bounds, primes_of


def build(n, p):
    ps = primes_of(n)
    k = len(ps)
    assert k >= 3 and p >= k+3
    a = [n//q for q in ps]
    core = [0, *a[:3]]
    leaves = [a[0]+v for v in a[3:]]
    leaves.extend([a[0]+a[1]]*(p-k-3))
    labels = [(x+1) % n for x in core+leaves]
    edges = list(combinations(range(4), 2)) + [(0, j) for j in range(4, len(labels))]
    assert len(edges) == p and gcd(n, *labels) == 1
    assert len(set(labels)) == k+1 or p > k+3
    return labels, edges


def check_restrictions(n, p):
    labels, edges = build(n, p)
    examined = 0
    for d in range(1, n):
        if n % d:
            continue
        x = [v % d for v in labels]
        core = set(x[:4])
        center = x[0]
        # Inspect the actual quotient multigraph, retaining parallel edges.
        weights = Counter(tuple(sorted((x[i], x[j]))) for i, j in edges if x[i] != x[j])
        for i, j in weights:
            if i not in core or j not in core:
                assert center in (i, j)
        if len(core) == 4:
            for i, j in combinations(x[:4], 2):
                w = weights[tuple(sorted((i, j)))]
                assert w >= 2 if (i, j) == (center, x[1]) else w == 1
        examined += 1
    return examined


def iterate(n, edges, initial, limit=2000):
    # Normalize the differences, then take their signed sums at vertices.
    y = initial
    d = len(y[0])
    previous = 0
    for _ in range(limit):
        z = [[0.]*d for i in range(n)]
        for i, j in edges:
            v = [a-b for a, b in zip(y[i], y[j])]
            length = sqrt(sum(t*t for t in v))
            assert length > 0
            for k, t in enumerate(v):
                z[i][k] += t/length
                z[j][k] -= t/length
        f = sum(t*t for row in z for t in row)
        assert f >= previous - 1e-10
        if f-previous < 1e-13:
            break
        previous, y = f, z
    return f


def starts(n, edges, d, seed, trials=12):
    rng = Random(seed)
    return max(iterate(n, edges, [[rng.gauss(0, 1) for _ in range(d)] for _ in range(n)])
               for _ in range(trials))


def space_value(t):
    # Unique maximum a in [sqrt(6), 3), derivative vanishes.
    lo, hi = sqrt(6), 3.
    for _ in range(48):
        a = (lo+hi)/2
        if (a+t)*sqrt(3-a*a/3) >= a:
            lo = a
        else:
            hi = a
    return t+t*t+12+a*a+2*t*a+6*sqrt(3-a*a/3)


def twelve_certificate():
    half = [(717, 392), (-632, 519), (-205, 816), (802, -76), (-26, -279), (-354, -764)]
    points = half + [(-x, -y) for x, y in half]
    # Lower-bound each distance by truncating at three decimal places.
    total = sum(isqrt(10**6*((x-u)**2+(y-v)**2))
                for (x, y), (u, v) in combinations(points, 2))
    lower = Fraction(total**2, 10**6*sum(x*x+y*y for x, y in points))
    pi_lo, _ = pi_bounds()

    def cot_upper(n):
        x = pi_lo/(2*n)
        assert 0 < x < 1
        return (1-x**2/2+x**4/24)/(x-x**3/6)

    assert lower > Fraction(69646, 100)
    assert 12*cot_upper(12)**2 < 693
    assert 11*(1+cot_upper(11))**2 < Fraction(69614, 100)
    print("12 points: exact lower bound", lower)


def experiment():
    print("leaves, F2 found, F3 formula, 1000 * loss gap estimate")
    for t in range(9):
        edges = list(combinations(range(4), 2))+[(0, 4+j) for j in range(t)]
        plane = starts(t+4, edges, 2, 310+t)
        space = starts(t+4, edges, 3, 710+t)
        assert abs(space-space_value(t)) < 1e-7
        if t == 0:
            assert abs(plane-(12+8*sqrt(2))) < 1e-9
        assert space > plane
        print(t, f"{plane:.9f} {space:.9f} {250*(space-plane)/(t+6)**2:.7f}")
    print("n, planar F found, regular n-gon, center plus regular (n-1)-gon")
    for n in range(4, 13):
        edges = list(combinations(range(n), 2))
        best = starts(n, edges, 2, n+500)
        ring = n/tan(pi/(2*n))**2
        center = (n-1)*(1+1/tan(pi/(2*(n-1))))**2
        print(n, f"{best:.7f} {ring:.7f} {center:.7f}")
        for m, target in ((n, ring), (n-1, center)):
            polygon = [[cos(2*pi*i/m), sin(2*pi*i/m)] for i in range(m)]
            if m < n:
                polygon.append([0., 0.])
            assert abs(iterate(n, edges, polygon, 1)-target) < 1e-9


if __name__ == "__main__":
    orders = [n for n in range(2, 1001) if len(primes_of(n)) >= 3] + [2310, 30030]
    checks = 0
    for n in orders:
        k = len(primes_of(n))
        for p in range(k+3, k+7):
            checks += check_restrictions(n, p)
    print(len(orders), "orders,", checks, "proper subgroup checks")
    twelve_certificate()
    experiment()
