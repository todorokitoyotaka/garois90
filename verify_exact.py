"""Checks for EXACT.md: P(N) = floor(k/2)+7 for every k >= 9 (standard library only)."""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

import itertools
import random
from math import sqrt
from multiprocessing import Pool

from verify_pd import I, ONE, P, ZERO, float_inverse, isum, least_pivot

K4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


# --- 1. the finite list of graphs ---------------------------------------------
def canon(v, E):
    """Canonical form of a loopless multigraph (minimum over colour-preserving orders)."""
    A = [[0]*v for _ in range(v)]
    for a, b in E:
        A[a][b] += 1
        A[b][a] += 1
    c = [tuple(sorted(r)) for r in A]
    for _ in range(3):
        c = [(c[i], tuple(sorted((A[i][j], c[j]) for j in range(v) if A[i][j]))) for i in range(v)]
        rank = {x: n for n, x in enumerate(sorted(set(c)))}
        c = [(rank[x],) for x in c]
    groups = [[i for i in range(v) if c[i] == x] for x in sorted(set(c))]
    best = None
    for p in itertools.product(*map(itertools.permutations, groups)):
        q = [i for g in p for i in g]
        t = tuple(A[q[i]][q[j]] for i in range(v) for j in range(i))
        best = t if best is None or t < best else best
    return v, best


def cores(limit):
    """Connected loopless multigraphs containing a subdivided K4, 2e-v-8 <= limit.

    Subdivide edges of K4 first (+1 each); then add pendants (+1) and edges (+2)."""
    level = {canon(4, K4): (4, K4)}
    subdivided = dict(level)
    for _ in range(limit):
        new = {}
        for v, E in level.values():
            for n, (a, b) in enumerate(E):
                g = v+1, E[:n]+E[n+1:]+((a, v), (b, v))
                new[canon(*g)] = g
        level = new
        subdivided.update(new)
    found, todo = dict(subdivided), list(subdivided.values())
    while todo:
        v, E = todo.pop()
        cost = 2*len(E)-v-8
        out = [(v+1, E+((i, v),)) for i in range(v)] if cost+1 <= limit else []
        if cost+2 <= limit:
            out += [(v, E+(e,)) for e in itertools.combinations(range(v), 2)]
        for g in out:
            key = canon(*g)
            if key not in found:
                found[key] = g
                todo.append(g)
    return list(found.values())


def bipartite(v, E, skip):
    side = {}
    for r in range(v):
        if r in side or r == skip:
            continue
        side[r], todo = 0, [r]
        while todo:
            x = todo.pop()
            for a, b in E:
                if x in (a, b) and skip not in (a, b):
                    y = a+b-x
                    if y not in side:
                        side[y] = 1-side[x]
                        todo.append(y)
                    elif side[y] == side[x]:
                        return False
    return True


def doubled_k4(v, E):
    """K4 with a multiple edge ij and an unloaded vertex l (AB.md, condition A1)."""
    if not set(K4) <= set(E) or any(b > 3 and E.count((a, b)) > 1 for a, b in E):
        return False
    if any(sum(x in e for e in E) != 1 for x in range(4, v)):
        return False
    loaded = {a for a, b in E if b > 3}
    w = lambda a, b: E.count((min(a, b), max(a, b)))
    return any(w(i, j) >= w(i, l)+w(j, l)
               for l in set(range(4))-loaded for i, j in itertools.combinations(set(range(4))-{l}, 2))


# Loopless components, by excess x = 2e-v; the triangle (x = 3) is treated in Lemma 5.
PIECES = [
    (0, 2, ((0, 1),)),
    (1, 3, ((0, 1), (1, 2))),
    (2, 4, ((0, 1), (1, 2), (2, 3))), (2, 4, ((0, 1), (0, 2), (0, 3))),
    (2, 2, ((0, 1), (0, 1))),
    (3, 5, ((0, 1), (1, 2), (2, 3), (3, 4))), (3, 5, ((0, 1), (0, 2), (0, 3), (0, 4))),
    (3, 5, ((0, 1), (1, 2), (2, 3), (2, 4))), (3, 3, ((0, 1), (0, 1), (1, 2)))]


def glue(v, E, i, pv, pE, r):
    name = {r: i}
    for x in range(pv):
        name.setdefault(x, v+len(name)-1)
    return v+pv-1, E+tuple(tuple(sorted((name[a], name[b]))) for a, b in pE)


# --- 2. interval proof that a graph has a positive gap --------------------------
def system(v, W, Y):
    """Enclosures of y_i - sum of weighted unit vectors, and of the Jacobian."""
    F = [list(y) for y in Y]
    J = [[ONE if x == y else ZERO for y in range(3*v)] for x in range(3*v)]
    for (i, j), w in W.items():
        t = I.of(w)
        z = [a-b for a, b in zip(Y[i], Y[j])]
        h = isum(x*x for x in z).sqrt().inv()
        n = [x*h for x in z]
        for c in range(3):
            F[i][c], F[j][c] = F[i][c]-t*n[c], F[j][c]+t*n[c]
            for e in range(3):
                u = t*h*((ONE if c == e else ZERO)-n[c]*n[e])
                for p, q in itertools.product((i, j), repeat=2):
                    a = J[3*p+c][3*q+e]
                    J[3*p+c][3*q+e] = a-u if p == q else a+u
    return F, J


def approximate(v, W, rng):
    """Floating-point fixed point iteration; nothing here is trusted."""
    y = [[rng.gauss(0, 2) for _ in range(3)] for _ in range(v)]
    for _ in range(20000):
        z = [[0.0]*3 for _ in range(v)]
        for (i, j), w in W.items():
            d = [a-b for a, b in zip(y[i], y[j])]
            h = w/sqrt(sum(x*x for x in d))
            for c in range(3):
                z[i][c] += h*d[c]
                z[j][c] -= h*d[c]
        step = max(abs(a-b) for p, q in zip(y, z) for a, b in zip(p, q))
        y = z
        if step < 1e-9:
            break
    return y


def rotate(y, a, b):
    dot = lambda p, q: sum(x*z for x, z in zip(p, q))
    unit = lambda p: [x/sqrt(dot(p, p)) for x in p]
    e = unit(y[a])
    f = unit([x-dot(y[b], e)*z for x, z in zip(y[b], e)])
    g = [e[1]*f[2]-e[2]*f[1], e[2]*f[0]-e[0]*f[2], e[0]*f[1]-e[1]*f[0]]
    y = [[dot(p, q) for q in (e, f, g)] for p in y]
    y[a][1] = y[a][2] = y[b][2] = 0.0
    return y


def certify(v, W, y, a, b, radius=2.0**-30):
    """A critical point Y exists near y, M(Y) >= 0 with kernel col(Y), and the
    edge directions span Sym(3). By EXACT.md section 5 the gap is positive.

    y_a lies on axis 1 and y_b in the 12-plane; the three equations dropped
    follow from rotation invariance since y_a1 and y_b2 do not vanish."""
    fixed = {3*a+1, 3*a+2, 3*b+2}
    var = [i for i in range(3*v) if i not in fixed]
    n = len(var)
    mid = lambda x: (x.a+x.b)/2**(P+1)
    for _ in range(8):                       # Newton steps, untrusted
        F, J = system(v, W, [[I.of(x) for x in r] for r in y])
        A = float_inverse([[mid(J[p][q]) for q in var] for p in var])
        step = [sum(x*mid(F[q//3][q % 3]) for x, q in zip(r, var)) for r in A]
        for p, d in zip(var, step):
            y[p//3][p % 3] -= d
        if max(map(abs, step)) < 1e-13:
            break
    R = I(-I.of(radius).b, I.of(radius).b)
    point = [[I.of(x) for x in r] for r in y]
    box = [[x if 3*i+c in fixed else x+R for c, x in enumerate(r)] for i, r in enumerate(point)]
    F, J0 = system(v, W, point)
    J = system(v, W, box)[1]
    A = [[I.of(x) for x in r] for r in float_inverse([[mid(J0[p][q]) for q in var] for p in var])]
    for r in range(n):                       # Krawczyk: K(box) inside the box
        k = -isum(A[r][m]*F[q//3][q % 3] for m, q in enumerate(var))
        for c in range(n):
            e = isum(A[r][m]*J[q][var[c]] for m, q in enumerate(var))
            k = k+((ONE if r == c else ZERO)-e)*R
        if not R.a < k.a <= k.b < R.b:
            raise ValueError("Krawczyk test failed")
    box[a][0].inv()                          # raises if it may vanish
    box[b][1].inv()
    M = [[ONE if i == j else ZERO for j in range(v)] for i in range(v)]
    rows = []
    for (i, j), w in W.items():
        x = [p-q for p, q in zip(box[i], box[j])]
        h = I.of(w)*isum(t*t for t in x).sqrt().inv()
        M[i][i], M[j][j] = M[i][i]-h, M[j][j]-h
        M[i][j] = M[j][i] = M[i][j]+h
        rows.append([x[p]*x[q] for p in range(3) for q in range(p, 3)])
    G = [[M[i][j]+isum(p*q for p, q in zip(box[i], box[j])) for j in range(v)] for i in range(v)]
    span = [[isum(r[p]*r[q] for r in rows) for q in range(6)] for p in range(6)]
    return min(least_pivot(G), least_pivot(span))


def prove(g, tries=12):
    v, E = g
    W = {e: E.count(e) for e in set(E)}
    rng, error = random.Random(1), None
    for _ in range(tries):
        y = approximate(v, W, rng)
        dot = lambda p, q: sum(x*z for x, z in zip(p, q))
        sine = lambda p, q: dot(p, p)*dot(q, q)-dot(p, q)**2
        try:
            a, b = max(itertools.combinations(range(v), 2), key=lambda t: sine(y[t[0]], y[t[1]]))
            return certify(v, W, rotate(y, a, b), a, b)
        except (ValueError, ZeroDivisionError) as e:
            error = e
    raise ValueError(f"not certified: {g}: {error}")


def attempt(g):
    try:
        return prove(g)
    except ValueError as e:
        return str(e)


# --- 3. sanity check of the counting lemma ---------------------------------------
def check_counting(rng, trials):
    """Random label sets: #colours joining >= 2 pairs is at most 2(v-k-1)."""
    tight = done = 0
    while done < trials:
        dims = [rng.choice((2, 2, 3)) for _ in range(rng.randint(1, 7))]
        V = {tuple(rng.randrange(d) for d in dims)}
        for _ in range(rng.randint(1, 14)):  # grow along edges to get many pairs
            x = list(rng.choice(sorted(V)))
            c = rng.randrange(len(dims))
            x[c] = rng.randrange(dims[c])
            V.add(tuple(x))
        pairs = [0]*len(dims)
        for x, y in itertools.combinations(V, 2):
            diff = [c for c in range(len(dims)) if x[c] != y[c]]
            if len(diff) == 1:
                pairs[diff[0]] += 1
        if min(pairs) == 0:
            continue
        s = len(V)-len(dims)-1
        many = sum(n >= 2 for n in pairs)
        assert s >= 0 and many <= 2*s
        tight += s > 0 and many == 2*s
        done += 1
    print(f"counting lemma: {done} random label sets, {tight} with equality")


def main():
    found = cores(3)
    flat = [g for g in found if any(bipartite(*g, h) for h in range(g[0]))]
    double = [g for g in found if g not in flat and doubled_k4(*g)]
    rest = [g for g in found if g not in flat and g not in double]
    print(f"cores of cost <= 3 containing K4: {len(found)};"
          f" flat by Lemma 3: {len(flat)}, by (A1): {len(double)}, remaining: {len(rest)}")
    assert (len(found), len(flat), len(double), len(rest)) == (54, 32, 3, 19)
    cases = {}
    for v, E in rest:
        for x, pv, pE in PIECES:
            if 2*len(E)-v-8+x <= 3:
                for i, r in itertools.product(range(v), range(pv)):
                    g = glue(v, E, i, pv, pE, r)
                    cases[canon(*g)] = g
    todo = list(cases.values())
    assert len(todo) == 57
    with Pool(4) as pool:
        out = pool.map(attempt, todo, chunksize=2)
        control = pool.map(attempt, flat[:8]+double)
    bad = [x for x in out if isinstance(x, str)]
    for x in bad:
        print(x)
    assert not bad
    print(f"glued graphs: {len(todo)} of {len(todo)} have a positive gap, least pivot {min(out):.5f}")
    assert all(isinstance(x, str) for x in control)
    print(f"control: {len(control)} flat graphs rejected by the same test")
    check_counting(random.Random(0), 20000)


if __name__ == "__main__":
    main()
