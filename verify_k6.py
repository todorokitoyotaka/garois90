"""K6 の F3 = (12√2+6)²/6 と F2 = (12+6√3)²/6 の計算機援用証明（K6.md）。numpy だけを使う。

証明書の係数は Q(√2)、Q(√3) で正確に扱い、不等式は外向きに丸めた区間演算で全域を調べる。
"""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

import sys, time
from fractions import Fraction as Q
import numpy as np

A0 = Q(67, 50)      # 最大点では |x_i| <= 1.34（K6.md）
RHO = {3: Q(1, 32), 2: Q(1, 1024)}      # 等号が成り立つ点の周りの立方体の半径（次元ごと）
# (k, p, q, 係数×10^6)。核 k の対称行列 H_k の (p, q) 成分
CERT = {
    3: [
        (0, 0, 0, 142833), (0, 0, 1, -11550), (0, 1, 1, 2701), (1, 0, 0, 1153683), (1, 0, 1, -282817),
        (1, 1, 1, 121692), (2, 0, 0, 237616), (2, 0, 1, -103291), (2, 1, 1, 52772), (3, 0, 0, 1756),
    ],
    2: [
        (0, 0, 0, 171025), (0, 0, 1, -18717), (0, 0, 2, -11068), (0, 1, 1, 17840), (0, 1, 2, -7135),
        (0, 2, 2, 5326), (1, 0, 0, 1384109), (1, 0, 1, -463596), (1, 0, 2, 61682), (1, 1, 1, 363985),
        (1, 1, 2, -91085), (1, 2, 2, 27035), (2, 0, 0, 370856), (2, 0, 1, -171047), (2, 0, 2, 7908),
        (2, 1, 1, 80584), (2, 1, 2, -4458), (2, 2, 2, 679), (3, 0, 0, 141077), (3, 0, 1, -77786),
        (3, 1, 1, 43081), (4, 0, 0, 38027), (4, 0, 1, -23567), (4, 1, 1, 14737), (5, 0, 0, 91),
    ],
}

class S:
    """x + y√m"""
    m = 2
    def __init__(s, x, y=0): s.x, s.y = Q(x), Q(y)
    def __add__(s, o): o = o if isinstance(o, S) else S(o); return S(s.x + o.x, s.y + o.y)
    def __neg__(s): return S(-s.x, -s.y)
    def __sub__(s, o): return s + (-(o if isinstance(o, S) else S(o)))
    def __mul__(s, o): o = o if isinstance(o, S) else S(o); return S(s.x * o.x + S.m * s.y * o.y, s.x * o.y + s.y * o.x)
    __radd__, __rmul__ = __add__, __mul__
    def inv(s): n = s.x**2 - S.m * s.y**2; return S(s.x / n, -s.y / n)
    def sign(s):
        a, b = (s.x > 0) - (s.x < 0), (s.y > 0) - (s.y < 0)
        return a if a == b or b == 0 else b if a == 0 else a if s.x**2 > S.m * s.y**2 else b
    def __float__(s): return float(s.x) + float(s.y) * S.m**.5
    def iv(s):
        """倍精度の区間。√m を有理数で挟んでから外向きに丸める"""
        r = Q(np.sqrt(float(S.m))); lo, hi = r * (1 - Q(1, 2**50)), r * (1 + Q(1, 2**50))
        assert lo**2 < S.m < hi**2
        e = [s.x + s.y * lo, s.x + s.y * hi]
        return np.nextafter(float(min(e)), -np.inf), np.nextafter(float(max(e)), np.inf)

# 多項式 {(i, j, l): 係数} は Σ 係数 a^i b^j t^l
def add(*ps):
    r = {}
    for c, p in ps:
        for e, v in p.items(): r[e] = v * c + r.get(e, 0)
    return r
def mul(p, q):
    r = {}
    for e, v in p.items():
        for f, w in q.items(): g = tuple(map(sum, zip(e, f))); r[g] = v * w + r.get(g, 0)
    return r
def diff(p, i): return {tuple(x - (j == i) for j, x in enumerate(e)): v * e[i] for e, v in p.items() if e[i]}
def at(p, t):   # a = b = 1
    s = S(0)
    for (_, _, l), v in p.items(): s = s + v * t**l
    return s
def zonal(r, k):
    """P_k(t)。平面はチェビシェフ、空間はルジャンドル"""
    u, v, t = {(0, 0, 0): Q(1)}, {(0, 0, 1): Q(1)}, {(0, 0, 1): Q(1)}
    for n in range(1, k + 1):
        u, v = v, add((Q(2) if r == 2 else Q(2 * n + 1, n + 1), mul(t, v)), (Q(-1) if r == 2 else Q(-n, n + 1), u))
    return u

def certificate(r):
    """二点不等式の右辺 p(a, b, t) を正確に作る"""
    S.m = 2 if r == 3 else 3
    lam = S(Q(1, 2), 1) if r == 3 else S(1, Q(1, 2))                # L*/12
    zero = (0, 4) if r == 3 else (0, 6)                             # 接点で消すため (1-a²) を掛ける核
    def f(k, p, v):
        e = lambda n: tuple(n * (i == v) for i in range(3))
        return {e(k + 2 * p): Q(1), e(k + 2 * p + 2): Q(-1)} if k in zero else {e(k + 2 * p): Q(1)}
    base = {(2, 0, 0): lam * Q(1, 5), (0, 2, 0): lam * Q(1, 5), (0, 0, 0): lam * Q(2, 5)}
    basis = []
    for k, p, q, _ in CERT[r]:
        w = Q(1 if p == q else 2)
        same = add((Q(1), mul(f(k, p, 0), f(k, q, 0))), (Q(1), mul(f(k, p, 1), f(k, q, 1))))
        cross = add((Q(1), mul(f(k, p, 0), f(k, q, 1))), (Q(1), mul(f(k, q, 0), f(k, p, 1))))
        basis.append(add((-w / 10, same), (-w / 2, mul(zonal(r, k), cross))))
    x = [S(Q(c, 10**6)) for *_, c in CERT[r]]
    # 等号の点 (1, 1, t) で g と微分が正確に 0 になる条件
    R = S(0, 1)
    pts = [(Q(0), R), (Q(-1), S(2))] if r == 3 else [(Q(1, 2), S(1)), (Q(-1, 2), R), (Q(-1), S(2))]
    rows = []
    for t, d in pts:
        assert (d * d - S(2 - 2 * t)).sign() == 0
        for D, val in [(lambda p: p, d), (lambda p: diff(p, 0), S(1 - t) * d.inv())] + ([(lambda p: diff(p, 2), -d.inv())] if t > -1 else []):
            rows.append([at(D(q), t) for q in basis] + [val - at(D(base), t)])
    # 係数を少しだけ動かして条件を満たす（選んだ列について正確に解く）
    n = len(x); res = [row[n] - sum((c * v for c, v in zip(row, x)), S(0)) for row in rows]
    M = [row[:n] + [e] for row, e in zip(rows, res)]; piv = []
    for i in range(len(M)):
        j = max((j for j in range(n) if j not in piv), key=lambda j: abs(float(M[i][j])))
        if all(c.sign() == 0 for c in M[i][:n]): assert M[i][n].sign() == 0; piv.append(None); continue
        inv = M[i][j].inv(); M[i] = [c * inv for c in M[i]]; piv.append(j)
        for h in range(len(M)):
            if h != i: c = M[h][j]; M[h] = [u - c * v for u, v in zip(M[h], M[i])]
    for i, j in enumerate(piv):
        if j is not None: x[j] = x[j] + M[i][n]
    for row in rows: assert (row[n] - sum((c * v for c, v in zip(row, x)), S(0))).sign() == 0
    print(f'  等号条件 {len(rows)} 個を正確に満たした。係数の修正は最大 {max(abs(float(M[i][n])) for i, j in enumerate(piv) if j is not None):.1e}')
    # H_k が正定値（消去の軸が全て正）
    for k in sorted({k for k, *_ in CERT[r]}):
        H = {(p, q): v for (kk, p, q, _), v in zip(CERT[r], x) if kk == k}; s = 1 + max(p for p, _ in H)
        H = [[H[min(i, j), max(i, j)] for j in range(s)] for i in range(s)]
        for i in range(s):
            assert H[i][i].sign() > 0, ('正定値でない', k)
            for h in range(i + 1, s):
                c = H[h][i] * H[i][i].inv(); H[h] = [u - c * v for u, v in zip(H[h], H[i])]
    return add((S(1), base), *zip(x, basis)), [t for t, _ in pts]

# 区間演算。各演算の後に一段外へ丸める
dn, up = (lambda x: np.nextafter(x, -np.inf)), (lambda x: np.nextafter(x, np.inf))
def iadd(x, y): return dn(x[0] + y[0]), up(x[1] + y[1])
def isub(x, y): return dn(x[0] - y[1]), up(x[1] - y[0])
def imul(x, y):
    c = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    return dn(np.minimum.reduce(c)), up(np.maximum.reduce(c))
def isq(x):
    lo = np.where((x[0] <= 0) & (x[1] >= 0), 0, np.minimum(x[0]**2, x[1]**2))
    return np.maximum(0, dn(lo)), up(np.maximum(x[0]**2, x[1]**2))
def isqrt(x): return np.maximum(0, dn(np.sqrt(np.maximum(0, x[0])))), up(np.sqrt(np.maximum(0, x[1])))
def idivpos(x, y):   # y > 0
    c = [x[0] / y[0], x[0] / y[1], x[1] / y[0], x[1] / y[1]]
    return dn(np.minimum.reduce(c)), up(np.maximum.reduce(c))

class Poly:
    """a, b について整理し、t の部分はホーナー法で評価する"""
    def __init__(s, p):
        g = {}
        for (i, j, l), v in p.items():
            v = v if isinstance(v, S) else S(v)
            if v.sign(): g.setdefault((i, j), {})[l] = v.iv()
        s.g = g
    def __call__(s, a, b, t):
        pw = lambda x: [(np.ones_like(x[0]),) * 2]
        A, B = pw(a), pw(b); z = np.zeros_like(a[0]); r = (z, z)
        for X, x in ((A, a), (B, b)):
            for _ in range(14): X.append((np.maximum(0, dn(X[-1][0] * x[0])), up(X[-1][1] * x[1])))
        for (i, j), c in s.g.items():
            h = (z, z)
            for l in range(max(c), -1, -1): h = iadd(imul(h, t), c.get(l, (0., 0.)))
            r = iadd(r, imul(h, imul(A[i], B[j])))
        return r

def verify(r):
    print(f'次元 {r}'); p, pts = certificate(r)
    P = Poly(p); G = [Poly(diff(p, i)) for i in range(3)]
    Hs = {(i, j): Poly(diff(diff(p, i), j)) for i in range(3) for j in range(i, 3)}
    two = (2., 2.); neg = lambda x: (-x[1], -x[0])
    def dist(a, b, t): return iadd(isq(isub(a, b)), imul(imul(two, imul(a, b)), isub((1., 1.), t)))   # d²
    def dD(a, b, t): return [imul(two, isub(a, imul(b, t))), imul(two, isub(b, imul(a, t))), neg(imul(two, imul(a, b)))]
    def hess(a, b, t):
        D = dist(a, b, t); d = isqrt(D); e = dD(a, b, t); d2 = imul(two, d); d3 = imul((4., 4.), imul(D, d))
        DD = {(0, 0): two, (1, 1): two, (2, 2): (0., 0.), (0, 1): neg(imul(two, t)), (0, 2): neg(imul(two, b)), (1, 2): neg(imul(two, a))}
        return {k: isub(Hs[k](a, b, t), isub(idivpos(DD[k], d2), idivpos(imul(e[k[0]], e[k[1]]), d3))) for k in Hs}
    def pd(H, n):
        """区間行列の全てが正定値（消去の軸が正）"""
        M = [[H[min(i, j), max(i, j)] for j in range(n)] for i in range(n)]; ok = True
        for i in range(n):
            ok = ok & (M[i][i][0] > 0); piv = np.where(M[i][i][0] > 0, M[i][i][0], 1.), np.where(M[i][i][0] > 0, M[i][i][1], 1.)
            for h in range(i + 1, n):
                for j in range(h, n):
                    q = isq(M[i][h]) if j == h else imul(M[i][h], M[i][j])
                    M[h][j] = isub(M[h][j], idivpos(q, piv)); M[j][h] = M[h][j]
        return ok
    rho = float(RHO[r])                                    # 2 進有限小数なので正確
    def grid(lo, hi, n): e = np.linspace(lo, hi, n + 1); return e[:-1], e[1:]
    # 1. 等号の点の近く。ヘッセ行列が正定値なら凸で、値と微分が 0 だから g >= 0
    n = 32
    for t0 in map(float, pts):
        end = t0 == -1
        x = grid(1 - rho, 1 + rho, n); y = grid(t0, t0 + rho, n) if end else grid(t0 - rho, t0 + rho, n)
        I = np.indices((n,) * 3).reshape(3, -1); box = [(x[0][I[0]], x[1][I[0]]), (x[0][I[1]], x[1][I[1]]), (y[0][I[2]], y[1][I[2]])]
        if end:   # t = -1 は端。t の増加方向に g が増え、t = -1 上では (a, b) について凸
            d = isqrt(dist(*box)); ok = isub(G[2](*box), idivpos(dD(*box)[2], imul(two, d)))[0] > 0
            assert ok.all(), 't 微分'
            box[2] = (np.full(n**3, -1.),) * 2; ok = pd(hess(*box), 2)
        else: ok = pd(hess(*box), 3)
        assert ok.all(), ('ヘッセ行列', t0, ok.mean())
    print(f'  等号の点 {len(pts)} 個の近傍: 合格')
    # 2. 残りの領域。平均値の定理の形で g > 0 を示し、だめなら最も効く方向に二等分
    top = float(np.nextafter(float(A0), 9)); N = 8; e = np.linspace(0, top, N + 1); u = np.linspace(-1, 1, 2 * N + 1)
    B = np.array([(e[i], e[i + 1], e[j], e[j + 1], u[k], u[k + 1]) for i in range(N) for j in range(i, N) for k in range(2 * N)])
    total = 0; depth = 0
    while len(B):
        depth += 1; assert depth < 60, '終わらない'; nxt = []
        for C in np.array_split(B, max(1, len(B) // 20000)):
            total += len(C); a, b, t = (C[:, 0], C[:, 1]), (C[:, 2], C[:, 3]), (C[:, 4], C[:, 5])
            near = np.zeros(len(C), bool)
            for t0 in map(float, pts): near |= (a[0] >= 1 - rho) & (a[1] <= 1 + rho) & (b[0] >= 1 - rho) & (b[1] <= 1 + rho) & (t[0] >= t0 - rho) & (t[1] <= t0 + rho)
            D = dist(a, b, t); d = isqrt(D); ok = near | (P(a, b, t)[0] > d[1]) | (b[1] < a[0])
            i = np.flatnonzero(~ok); C = C[i]
            if not len(C): continue
            a, b, t = [(C[:, 2 * k], C[:, 2 * k + 1]) for k in range(3)]; D = (D[0][i], D[1][i])
            m = [(x[0] + x[1]) / 2 for x in (a, b, t)]; mi = [(x, x) for x in m]
            g0 = isub(P(*mi), isqrt(dist(*mi)))[0]; sm = D[0] > 1e-6; safe = (np.where(sm, D[0], 1.), np.where(sm, D[1], 1.))
            e = dD(a, b, t); s2 = imul(two, isqrt(safe)); drop = np.zeros((3, len(C))); low = g0
            for k, x in enumerate((a, b, t)):
                gk = isub(G[k](a, b, t), idivpos(e[k], s2)); w = up(np.maximum(x[1] - m[k], m[k] - x[0]))
                drop[k] = up(np.maximum(abs(gk[0]), abs(gk[1])) * w); low = dn(low - drop[k])
            bad = ~(sm & (low > 0)); C = C[bad]; ax = np.where(sm, drop.argmax(0), 0)[bad]
            wide = np.array([C[:, 1] - C[:, 0], C[:, 3] - C[:, 2], C[:, 5] - C[:, 4]]); ax = np.where(sm[bad], ax, wide.argmax(0))
            for h in range(2):
                E = C.copy(); j = np.arange(len(C)); mid = (E[j, 2 * ax] + E[j, 2 * ax + 1]) / 2; E[j, 2 * ax + 1 - h] = mid; nxt.append(E)
        B = np.concatenate(nxt) if nxt else np.empty((0, 6))
        if '-v' in sys.argv: print('   ', depth, len(B), flush=True)
        assert len(B) < 4 * 10**6, '箱が多すぎる'
    print(f'  残りの領域: {total:,} 個の箱で合格')

if __name__ == '__main__':
    for r in (3, 2):
        t = time.time(); verify(r); print(f'  F{r}(K6) = {"(12√2+6)²/6" if r == 3 else "(12+6√3)²/6"} を確認（{time.time()-t:.0f} 秒）')
