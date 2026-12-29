"""Exact checks for the counterexamples to A and scalar estimates in B."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)


def example(t, m):
    k = 3+t+2*m
    primes = PRIMES[:k]
    n = prod(primes)
    a = [n//q for q in primes]
    core = [0, *a[:3]]
    leaves = [a[0]+v for v in a[3:3+t]]
    isolated = [a[j % 2]+a[3+t+j] for j in range(2*m)]
    labels = [x+1 for x in core+leaves+isolated]
    edges = list(combinations(range(4), 2))
    edges.extend((0, 4+i) for i in range(t))
    edges.extend((4+t+2*i, 5+t+2*i) for i in range(m))
    assert len(set(labels)) == k+1 and gcd(n, *labels) == 1
    assert len(edges) == 6+t+m and len(set(edges)) == len(edges)
    assert all(0 <= x < n for x in labels)
    return n, labels, edges


def classify(labels, edges, d, t, m):
    # Rebuild the multigraph using only the labels modulo d.
    residues = [x % d for x in labels]
    core = list(dict.fromkeys(residues[:4]))
    other = set(residues) - set(core)
    pairs = Counter(tuple(sorted((residues[i], residues[j]))) for i, j in edges
                    if residues[i] != residues[j])
    neighbors = {v: set() for v in other}
    counts = Counter()
    for (x, y), w in pairs.items():
        for v, u in ((x, y), (y, x)):
            if v in other:
                neighbors[v].add(u)
                if u in core:
                    counts[u] += w
    # Each outside vertex is pendant or part of an isolated edge.
    assert all(len(ns) == 1 for ns in neighbors.values())
    if len(core) < 4:
        return "core <= 3"

    def weight(i, j):
        return pairs[tuple(sorted((core[i], core[j])))]

    assert all(weight(i, j) == 1 for i, j in combinations(range(4), 2)
               if (i, j) not in ((0, 1), (1, 2)))
    w, v = weight(0, 1), weight(1, 2)
    s = [counts[x] for x in core]
    assert w >= 1 and 1 <= v <= m+1 and s[3] == 0
    assert s[1]+s[2]+v-1 <= m and s[0]+w-1 == t
    if v >= 2:
        return "12 multiple"
    if w >= 2:
        return "01 multiple"
    if s[1]+s[2] >= 1:
        assert s[0] >= 9
        return "added pendant"
    return "positive gap"


def check_all(t, m):
    k = 3+t+2*m
    n, labels, edges = example(t, m)
    assert classify(labels, edges, n, t, m) == "positive gap"
    divisors = [1]
    for q in PRIMES[:k]:
        divisors += [d*q for d in divisors]
    assert len(set(divisors)) == 2**k and max(divisors) == n
    cases = Counter(classify(labels, edges, d, t, m) for d in divisors if d != n)
    assert cases == {
        "core <= 3": 7*2**(k-3),
        "12 multiple": 2**t*(4**m-3**m),
        "01 multiple": 3**m*(2**t-1),
        "added pendant": 3**m-1,
    }
    print(f"N={n}, k={k}, p={len(edges)}, {sum(cases.values())} proper divisors", dict(cases))


def check_b():
    # For t=1, bound c = 1/sqrt(2) in each squared term separately.
    lo, hi = Q(707, 1000), Q(708, 1000)
    assert lo**2 < Q(1, 2) < hi**2
    plane = (1 + Q(18, 5)**2 + (1+2*lo)**2
             + 2*((Q(4, 5)-hi)**2 + (Q(8, 5)+lo)**2))
    assert plane > Q(152, 5)
    space = Q(125, 4)
    assert (space-Q(152, 5))/196 < (12-16*hi)/144
    # R >= 10/3. Bounds for curvature, diagonal and mixed terms.
    R = Q(10, 3)
    assert R**2+3 > Q(11, 3)**2
    assert 1-9/Q(11, 3)**3 > Q(4, 5)
    assert (R**2-3)*R > 3*(R+2)
    assert 1+Q(11, 3)/R == Q(21, 10)
    assert Q(21, 10)**2*3/((R-2)**2*4) < Q(8, 5)**2
    print("B: strict initial comparison and scalar bounds verified")


if __name__ == "__main__":
    for t in (9, 10):
        for m in (1, 2):
            check_all(t, m)
    check_b()
