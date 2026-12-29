"""Count minimum witnesses before/after changing the cyclic generator."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

from math import comb, gcd, prod, sin, pi, isclose

from verify_dimensions import prediction, primes_of, witnesses


def counts(n):
    """Return (all, unit orbits, multiplicity-free, their orbits)."""
    if n == 2:
        return (0, 0, 0, 0)
    ps = primes_of(n)
    odd = [p for p in ps if p != 2]
    if n % 8 == 0 or any(n % (p*p) == 0 for p in odd):
        raw = orbits = 1
        for p in ps:
            power = p
            while n % (power*p) == 0:
                power *= p
            raw *= comb(p, 2)
            if power == p:
                orbits *= (p+1)//2
            else:
                raw *= power//p - power//(p*p)
                orbits *= max(1, (p-1)//2)
    elif n % 4 == 0 and len(odd) == 1:
        h = (odd[0]-1)//2
        return h*(h+1), 1+h//2, h*(h-1), h//2
    else:
        sizes = prod((p-1)//2 for p in odd)
        if (len(odd) + (n % 4 == 0)) % 2:
            raw, orbits = 2*sizes, 1
        else:
            orbits = comb(len(odd), 2)
            raw = 4*sizes*orbits
    return raw, orbits, raw, orbits


def check(n):
    size = prediction(n)
    solutions = set(witnesses(n, size or 1))
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    free = {xs for xs in solutions if len(set(xs)) == len(xs)}
    remaining = solutions.copy()
    orbits = simple = 0
    while remaining:
        xs = min(remaining)
        orbit = {tuple(sorted(u*x % n for x in xs)) for u in units}
        assert orbit <= remaining
        remaining -= orbit
        orbits += 1
        simple += xs in free
    result = len(solutions), orbits, len(free), simple
    assert result == counts(n), (n, result, counts(n))
    if n in (60, 84, 132):
        p, q = primes_of(n)[1:]
        score = sin(pi/p)*sin(pi/q)
        for xs in solutions:
            actual = min(abs(sum(sin(2*pi*(t*x % n)/n) for x in xs))/size for t in units)
            assert isclose(actual, score, abs_tol=1e-13, rel_tol=0)
        print(f"C{n} S = {score:.9f}")
    return result


if __name__ == "__main__":
    orders = [*range(2, 101), 105, 132, 175]
    for n in orders:
        print(n, *check(n), flush=True)
    print(f"{len(orders)} orders verified")
