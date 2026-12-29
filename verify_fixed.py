"""Independent subgroup searches and direct real/complex matrix checks."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from collections import Counter, defaultdict
from cmath import exp
from itertools import combinations, product
from math import cos, gcd, isclose, pi, prod, sin, sqrt

from verify_dimensions import primes_of


def exact_on(order, labels):
    mult = Counter(min(x % order, -x % order) for x in labels)
    return all(2*x % order == 0 or count % 2 == 0 for x, count in mult.items())


def search(n):
    # A maximal loss forces distinct, nonreal pairs. Each maximal subgroup
    # records the parity of its nonreal multiplicities in disjoint bits.
    signatures, bits = {}, {}
    for x in range(1, (n+1)//2):
        signature = 0
        for p in primes_of(n):
            d = n//p
            y = min(x % d, -x % d)
            if 2*y % d:
                signature |= 1 << bits.setdefault((d, y), len(bits))
        signatures[x] = signature

    def halves(size):
        for xs in combinations(signatures, size):
            sig = 0
            for x in xs:
                sig ^= signatures[x]
            yield sig, xs

    for size in range(1, 9):
        left = defaultdict(list)
        for sig, xs in halves(size//2):
            left[sig].append(xs)
        solutions = []
        for sig, ys in halves(size-size//2):
            for xs in left.get(sig, ()):
                if xs and xs[-1] >= ys[0]:
                    continue
                labels = xs + ys
                if gcd(n, *labels) == 1:
                    assert all(exact_on(d, labels) for d in range(1, n) if n % d == 0)
                    solutions.append(labels)
        if solutions:
            return size, solutions
    return None, []


def predicted(n):
    ps = primes_of(n)
    if n == 2:
        return None, 0
    if n % 8 and all(n % (p*p) for p in ps if p != 2):
        return 2**(len(ps)-1), prod((p-1)//2 for p in ps if p != 2)
    choices = 1
    for p in ps:
        power = p
        while n % (power*p) == 0:
            power *= p
        choices *= p*(p-1)//2
        if power > p:
            choices *= power//p - power//(p*p)
    return 2**len(ps), choices//2


def dot(v, w):
    return sum(x.conjugate()*y for x, y in zip(v, w))


def check_frame(rows, real):
    for i, v in enumerate(rows):
        for j, w in enumerate(rows):
            value = dot(v, w)
            assert abs((value.real if real else value) - (i == j)) < 1e-12


def leakage(order, labels, leaf, real):
    # The remaining leaves are isometric translates commuting with H.
    retained = 0
    for t in range(order):
        diagonal = [exp(2j*pi*((x*t) % order)/order) for x in labels]
        for v in leaf:
            moved = [a*b for a, b in zip(diagonal, v)]
            for w in leaf:
                z = dot(w, moved)
                retained += z.real**2 if real else abs(z)**2
    return 1 - retained/(order*len(leaf))


def four(order, labels):
    # J = i, K(z,w) = (-conj(w),conj(z)) in each successive pair.
    m = len(labels)
    chars = [x for y in labels for x in (y, -y)]
    groups = defaultdict(list)
    for i, x in enumerate(labels):
        groups[min(x % order, -x % order)].append(2*i + (x % order > -x % order))

    def k(v):
        return [(-1 if i % 2 == 0 else 1)*v[i ^ 1].conjugate() for i in range(2*m)]

    def axis(i, j, a, b):
        v = [0j]*(2*m)
        v[i], v[j] = a/sqrt(2), b/sqrt(2)
        return v

    leaf, odd = [], 0
    for x, indices in groups.items():
        if 2*x % order == 0:
            for i in indices:
                leaf.append([complex(i == j) for j in range(2*m)])
            continue
        while len(indices) >= 2:
            i, j = indices.pop(), indices.pop() ^ 1
            leaf.extend([axis(i, j, 1, 1), axis(i, j, 1j, -1j)])
        if indices:
            odd += 1
            i = indices.pop()
            leaf.append(axis(i, i ^ 1, 1, 1j))
    parent = leaf + [k(v) for v in leaf]
    check_frame(parent + [[1j*x for x in v] for v in parent], True)
    assert abs(leakage(order, chars, parent, True)) < 1e-12
    result = leakage(order, chars, leaf, True)
    assert abs(result-odd/(2*m)) < 1e-12
    return result


def cycle(p):
    # Complex 2-planes in C^(2p), one real rotation in each S eigenspace.
    step = pi*(p-1)/(2*p)
    leaf = [[], []]
    for t in range(p):
        c, s = cos(step*t)/sqrt(p), sin(step*t)/sqrt(p)
        leaf[0].extend([c, -s])
        leaf[1].extend([s, c])
    rows = [[v*exp(2j*pi*r*(j//2)/p) for j, v in enumerate(row)]
            for r in range(p) for row in leaf]
    check_frame(rows, False)
    labels = [x for t in range(p) for x in (t, (t+1) % p)]
    value = leakage(p, labels, leaf, False)
    assert isclose(value, 1-(3+cos(pi/p))/(2*p), abs_tol=1e-12, rel_tol=0)
    best = max(sum(bits[i] != bits[i-1] for i in range(p))
               for bits in product(range(2), repeat=p))
    assert best == p-1
    discrete = 1-(p+best)/(p*p)
    assert value < discrete
    print(f"p={p}: coordinate={discrete:.9f}, optimal={value:.9f}")


def edge_rows(x):
    # P = (I + x.sigma)/2. The rows of B are the two eigenbras.
    a, b, c = x
    if c == -1:
        return (0, 1), (1, 0)
    u = sqrt((1+c)/2)
    v = complex(a, b)/(2*u)
    return (u, v.conjugate()), (-v, u)


def tetrahedron(p):
    edges = list(combinations(range(4), 2))
    if p == 7:
        edges.append((4, 4))
    labels = [x for edge in edges for x in edge]

    def direct(vectors):
        leaf = [[], []]
        for x in vectors:
            for row in edge_rows(x):
                for i in range(2):
                    leaf[i].append(row[i]/sqrt(p))
        rows = [[v*exp(2j*pi*r*(j//2)/p) for j, v in enumerate(row)]
                for r in range(p) for row in leaf]
        check_frame(rows, False)
        return leakage(p, labels, leaf, False)

    def directions(points):
        for i, j in edges:
            if i == j:
                yield (0, 0, 1)
                continue
            gap = [a-b for a, b in zip(points[i], points[j])]
            norm = sqrt(sum(a*a for a in gap))
            yield tuple(a/norm for a in gap)

    coordinate = min(direct([(0, 0, x) for x in signs])
                     for signs in product((-1, 1), repeat=p))
    square = direct(directions([(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]))
    optimum = direct(directions([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]))
    for actual, score in [(coordinate, 20), (square, 12+8*sqrt(2)), (optimum, 24)]:
        assert abs(actual - (1-(36+4*(p-6)+score)/(4*p*p))) < 1e-12
    assert coordinate > square > optimum
    print(f"K4 p={p}: coordinate={coordinate:.9f}, square={square:.9f}, complex={optimum:.9f}")


if __name__ == '__main__':
    for p in (6, 7):
        tetrahedron(p)
    for p in (3, 5, 7, 9, 11, 13):
        cycle(p)
    for order, labels in [(12, [1, 5]), (6, [1, 5]), (4, [1, 5]),
                          (11, [0, 1, 10, 2]), (8, [4, 1, 1, 1, 3])]:
        print(f"C{order} {labels}: {four(order, labels):.6f}")
    for order in range(2, 121):
        m, solutions = search(order)
        assert (m, len(solutions)) == predicted(order), (order, m, len(solutions))
        if order in (12, 15, 30, 45, 60, 90, 120):
            print(order, m, len(solutions), solutions[0])
    print("119 orders verified")
