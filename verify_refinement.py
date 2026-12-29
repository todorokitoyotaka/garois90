"""Construct nested orthogonal partitions and test their losses (stdlib)."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isclose, pi, sqrt

from verify_dimensions import primes_of


def optimum(n, a, b, count):
    """a real characters, b unmatched nonreal characters, count leaves per side."""
    assert 0 <= a <= a+b <= n and (n-a-b) % 2 == 0 and n % count == 0
    return Fraction(max(b, count-a if (n//count) % 2 else 0), 2*n)


def split(node, arity):
    # A node contains single axis indices and pairs of indices in intact planes.
    singles, planes = node
    size, remainder = divmod(len(singles) + 2*len(planes), arity)
    assert size and not remainder
    # An odd child needs at least one single. Cut only as many planes as needed.
    cuts = max(0, arity - len(singles))//2 if size % 2 else 0
    lines = singles + [x for plane in planes[:cuts] for x in plane]
    base, extra = divmod((len(lines) - arity*(size % 2))//2, arity)
    i, j = 0, cuts
    for child in range(arity):
        length = size % 2 + 2*(base + (child < extra))
        pairs = (size - length)//2
        assert 0 <= length <= size
        yield lines[i:i+length], planes[j:j+pairs]
        i += length
        j += pairs
    assert i == len(lines) and j == len(planes)


def levels(n, a, b, path):
    nodes = [(list(range(a+b)), [(i, i+1) for i in range(a+b, n, 2)])]
    yield nodes
    for arity in path:
        nodes = [child for node in nodes for child in split(node, arity)]
        yield nodes


def indices(node):
    singles, planes = node
    return singles + [x for pair in planes for x in pair]


def loss(parts, a, b):
    """Count axes whose rotation partner is outside their leaf."""
    owner = {x: i for i, part in enumerate(parts) for x in part}
    cuts = sum(owner[x] != owner[x+1] for x in range(a+b, len(owner), 2))
    return Fraction(b + 2*cuts, 2*len(owner))


def prime_paths(n):
    if n == 1:
        yield ()
    for p in primes_of(n):
        for path in prime_paths(n//p):
            yield (p, *path)


def check_tree(n, a, b, path):
    parents = [set(range(n))]
    for nodes in levels(n, a, b, path):
        parts = [indices(node) for node in nodes]
        assert sorted(x for part in parts for x in part) == list(range(n))
        assert all(len(part)*len(parts) == n for part in parts)
        arity = len(parts)//len(parents)
        assert all(parents[i//arity].issuperset(part) for i, part in enumerate(parts))
        parents = list(map(set, parts))
        assert loss(parts, a, b) == optimum(n, a, b, len(parts))


def partitions(xs, size):
    """All unordered equal-size partitions of distinct axes."""
    if not xs:
        yield ()
        return
    for rest in combinations(xs[1:], size-1):
        block = (xs[0], *rest)
        for tail in partitions([x for x in xs if x not in block], size):
            yield (block, *tail)


def check_partitions(n):
    for count in range(1, n+1):
        if n % count:
            continue
        choices = list(partitions(list(range(n)), n//count))
        for t in range(n % 2, n+1, 2):
            for a in range(t+1):
                best = min(loss(parts, a, t-a) for parts in choices)
                assert best == optimum(n, a, t-a, count)


def basis(order, labels):
    """W basis in complex coordinates, with J = multiplication by i."""
    m = Counter(x % order for x in labels)
    real, unmatched, pairs = [], [], []
    for x in sorted(m):
        y = -x % order
        if x == y:
            real.extend([x]*m[x])
        else:
            unmatched.extend([x]*max(0, m[x]-m[y]))
            if x < y:
                pairs.extend([(x, y)]*min(m[x], m[y]))
    exponents = real + unmatched + [x for pair in pairs for x in pair]
    n = len(labels)
    axes = [[complex(i == j) for j in range(n)] for i in range(n)]
    for i in range(len(real)+len(unmatched), n, 2):
        axes[i][i:i+2] = [1/sqrt(2), 1/sqrt(2)]
        axes[i+1][i:i+2] = [1j/sqrt(2), -1j/sqrt(2)]
    return len(real), len(unmatched), exponents, axes


def inner(x, y):
    return sum(u.conjugate()*v for u, v in zip(x, y)).real


def direct(order, labels, path):
    """Check both sides by matrix entries, independent of the cut-count rule."""
    n = len(labels)
    a, b, exponents, axes = basis(order, labels)
    axes += [[1j*z for z in row] for row in axes]
    assert all(isclose(inner(u, v), float(i == j), abs_tol=1e-12)
               for i, u in enumerate(axes) for j, v in enumerate(axes))
    weights = [[0.0]*(2*n) for _ in axes]
    for t in range(order):
        diagonal = [exp(2j*pi*t*x/order) for x in exponents]
        for i, row in enumerate(axes):
            moved = [z*w for z, w in zip(row, diagonal)]
            for j, target in enumerate(axes):
                weights[i][j] += inner(moved, target)**2 / (order*2*n)
    values = []
    for nodes in levels(n, a, b, path):
        owner = {x+side*n: (side, k) for side in (0, 1)
                 for k, node in enumerate(nodes) for x in indices(node)}
        value = sum(w for i, row in enumerate(weights)
                    for j, w in enumerate(row) if owner[i] != owner[j])
        target = optimum(n, a, b, len(nodes))
        assert isclose(value, float(target), abs_tol=1e-12)
        values.append(str(target))
    print(f"C{order}, a={a}, b={b}, path={path}:", ' -> '.join(values))


if __name__ == '__main__':
    for n in range(1, 11):
        check_partitions(n)
    tested = 0
    for n in range(1, 49):
        for path in prime_paths(n):
            for t in range(n % 2, n+1, 2):
                for a in range(t+1):
                    check_tree(n, a, t-a, path)
                    tested += 1
    print(f"Partitions through n=10 and {tested} trees verified")
    for d in (30, 15, 10, 6):
        for path in prime_paths(6):
            direct(d, [16, 20, 21, 24, 25, 29], path)
    for path in prime_paths(10):
        direct(11, range(1, 11), path)
    direct(5, [0, 1, 4, 1, 4, 2], (2, 3))
    direct(5, [1, 4]*5 + [2, 2], (2, 2, 3))
