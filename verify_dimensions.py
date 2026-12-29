"""Independent exact checks of the dimensions and sine rankings in REVIEW.md."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd


def primes_of(n):
    divisors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            divisors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        divisors.append(n)
    return divisors


def prediction(n):
    ps = primes_of(n)
    k = len(ps)
    if n == 2:
        return None
    if n % 8 == 0 or any(p > 2 and n % (p*p) == 0 for p in ps):
        return 2**k
    if n % 4 == 0 and k == 2:
        return 4
    swaps = k - (n % 4 == 2)
    if swaps % 2:
        return 2**(k-1)
    return 3 * 2**(k-2)


def halves(n, size, signatures):
    for xs in combinations_with_replacement(signatures, size):
        if any(n-x in xs for x in xs):
            continue
        # Any digit in the sum of the two signatures is in [-8,8].
        # Modulo 11 it vanishes only at zero. Repeat for the higher digits.
        yield sum(signatures[x] for x in xs), xs


def restriction_signatures(n):
    # Encode the antisymmetric multiplicities after restriction to each
    # maximal subgroup. Use one digit per non-self-dual pair.
    digits = {}
    signatures = {}
    primes = primes_of(n)
    for x in range(1, n):
        if 2*x == n:
            continue
        value = 0
        for p in primes:
            d = n // p
            a, b = x % d, -x % d
            if a != b:
                key = (d, min(a, b))
                pos = digits.setdefault(key, len(digits))
                value += (1 if a < b else -1) * 11**pos
        signatures[x] = value

    return signatures


def witnesses(n, size, signatures=None):
    """Enumerate at a fixed dimension, independent of the orbit formulas."""
    assert 1 <= size <= 8
    if signatures is None:
        signatures = restriction_signatures(n)
    # Group by the largest label of the left half.
    # Split into ranges to bound memory at dimension eight.
    cut = size//2
    width = 12 if size == 8 else n
    for lo in range(1, n, width):
        hi = lo + width
        left = {}
        for sig, xs in halves(n, cut, {x: s for x, s in signatures.items() if x < hi}):
            if xs and xs[-1] < lo:
                continue
            left.setdefault(sig, []).append(xs)
        for sig, ys in halves(n, size - cut, {x: s for x, s in signatures.items() if x >= lo}):
            for xs in left.get(-sig, ()):
                if xs and xs[-1] > ys[0]:
                    continue
                if any(n-x in ys for x in xs) or gcd(n, *xs, *ys) != 1:
                    continue
                labels = xs + ys
                for d in range(1, n):
                    if n % d == 0:
                        assert Counter(x % d for x in labels) == Counter(-x % d for x in labels)
                yield labels


def minimum(n, cap):
    signatures = restriction_signatures(n)
    for size in range(1, cap + 1):
        labels = next(witnesses(n, size, signatures), None)
        if labels:
            return size, labels
    return None, ()


def exact_quotient(poly, divisor):
    """Divide by a monic polynomial with coefficients in ascending order."""
    assert divisor[-1] == 1
    rem = list(poly)
    result = [0] * (len(rem) - len(divisor) + 1)
    for shift in reversed(range(len(result))):
        coeff = rem[shift + len(divisor) - 1]
        result[shift] = coeff
        for i, a in enumerate(divisor):
            rem[shift+i] -= coeff*a
    assert not any(rem)
    return result


@lru_cache(None)
def cyclotomic(n):
    poly = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly = exact_quotient(poly, cyclotomic(d))
    return tuple(poly)


def verify_polynomial(n, witness):
    f = [0] * (n+1)
    for a in witness:
        f[a] += 1
        f[n-a] -= 1
    psi = exact_quotient([-1] + [0]*(n-1) + [1], cyclotomic(n))
    q = exact_quotient(f, psi)
    assert q == q[::-1] and q[0] == 0
    assert sum(map(abs, f)) == 2*len(witness)


def arctan_bounds(q):
    # Alternating series for atan(1/q) after 20 and 21 terms.
    low = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(20))
    return low, low + Fraction(1, 41*q**41)


def pi_bounds():
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    return 16*a - 4*d, 16*b - 4*c


SCALE = 10**20


def sine_bounds(t, p, pi_interval):
    # Round the angle down, then use |sin(x)-sin(y)| <= |x-y|.
    low, high = pi_interval
    x = Fraction((low*t*SCALE)//p, SCALE)
    assert 0 <= x < 2
    term = value = x
    for k in range(1, 14):
        term *= -x*x / ((2*k)*(2*k+1))
        value += term
    # The last included term is negative. The next one is positive.
    upper = value - term*x*x/(28*29)
    error = high*t/p - x
    lo = int((value-error)*SCALE)
    hi = int((upper+error)*SCALE) + 1
    assert 0 < lo <= hi
    return lo, hi


def rankings(p, pi_interval):
    # Sign and inversion of r permute the same unordered distance pairs.
    dist = [min(i, p-i) for i in range(p)]
    choices = range(1, p//2+1)
    intervals = {t: sine_bounds(t, p, pi_interval) for t in choices}
    scores = {}
    for r in choices:
        pairs = [(t, dist[t*r % p]) for t in choices]
        scores[r] = (
            min(intervals[x][0]*intervals[y][0] for x,y in pairs),
            min(intervals[x][1]*intervals[y][1] for x,y in pairs),
            min(x*y for x,y in pairs),
        )
    best = max(choices, key=lambda r: scores[r][0])
    winners = {best, dist[pow(best, -1, p)]}
    # No assumption about approximate ties. A further tie would fail the check.
    assert all(scores[r][1] < scores[best][0] for r in choices if r not in winners)
    top = max(score[2] for score in scores.values())
    integers = {r for r in choices if scores[r][2] == top}
    return winners, integers


if __name__ == "__main__":
    for order in range(2, 101):
        expected = prediction(order)
        size, witness = minimum(order, 8)
        print(order, size, witness, flush=True)
        assert size == expected, (order, expected, size, witness)
        if witness:
            verify_polynomial(order, witness)
    pi_interval = pi_bounds()
    primes = [p for p in range(3, 200, 2) if primes_of(p) == [p]]
    disagreements = []
    for p in primes:
        sine, integers = rankings(p, pi_interval)
        if sine.isdisjoint(integers):
            disagreements.append(p)
            print(p, sorted(sine), sorted(integers))
    assert len(primes) == 45 and disagreements == [97, 163]
