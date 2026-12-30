"""RATIO.md の数値検算（numpy、約20秒）。F の探索値は下界であり、証明ではない。"""
if not __debug__:
    raise SystemExit("Run without -O: the checks are assert statements.")

import numpy as np
c = 3 * np.pi**2 / 32
rng = np.random.default_rng(1)
K = lambda n: np.ones((n, n)) - np.eye(n)

def F(W, r, starts=60, it=600):
    y = rng.normal(size=(starts, len(W), r))
    for _ in range(it):
        d = y[:, :, None] - y[:, None]
        z = (W[None, ..., None] * d / np.maximum(np.linalg.norm(d, axis=-1), 1e-14)[..., None]).sum(2)
        y = z / np.linalg.norm(z, axis=(1, 2), keepdims=True)
    return ((W * np.linalg.norm(y[:, :, None] - y[:, None], axis=-1)).sum((1, 2)) / 2).max()**2

# 定理1に使う平均
v = rng.normal(size=(10**6, 3)); v /= np.linalg.norm(v, axis=1)[:, None]
s = np.hypot(v[:, 0], v[:, 1])
assert abs(s.mean() - np.pi / 4) < 2e-3 and abs((s**2).mean() - 2 / 3) < 2e-3
# 定理1と定理2
for n in (4, 5, 6, 7, 8, 12, 20):
    a, b = F(K(n), 2, 200 if n < 9 else 60), F(K(n), 3)
    assert a <= np.pi**2 / 24 * n * (n**2 - 1) and b >= 4 / 9 * n * (n - 1)**2 and c <= a / b <= c * (n + 1) / (n - 1)
    print(f'K{n}: F2/F3 = {a/b:.5f}  gamma = {(b-a)/(n*(n-1))**2:.7f}')
assert abs(F(K(6), 2, 200) - (12 + 6 * 3**.5)**2 / 6) < 1e-6 and abs(F(K(6), 3) - (12 * 2**.5 + 6)**2 / 6) < 1e-6
m = 1
for _ in range(150):
    n = rng.integers(4, 10); W = np.triu(rng.integers(0, 4, (n, n)), 1); W = (W + W.T) * 1.
    if W.any(): m = min(m, F(W, 2, 30, 250) / F(W, 3, 15, 250))
assert m >= c
print(f'無作為なグラフの最小比 {m:.5f} >= c = {c:.5f}\n全て一致')
