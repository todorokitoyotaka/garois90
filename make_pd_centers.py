"""Write pd_centers.json: approximate critical points used by verify_pd.py.

Needs numpy. Nothing here is trusted; verify_pd.py proves what it uses."""
import json
from pathlib import Path

import numpy as np

from verify_pd import H, I, P, system, terms


def approx(w, s, dim, seed=0):
    rng, best = np.random.default_rng(seed), None
    n = 40
    y = rng.normal(size=(n, 6, dim))*(1.5+np.array(s)[None, :, None])
    I, J = np.array(H).T
    B = np.zeros((9, 6))
    B[range(9), I], B[range(9), J] = 1, -1
    s_, w_ = np.array(s, float)[None, :, None], np.array(w, float)[None, :, None]
    for _ in range(4000):
        d = np.einsum('ev,nvr->ner', B, y)
        d /= np.maximum(np.linalg.norm(d, axis=2, keepdims=True), 1e-300)
        z = np.einsum('ev,ner->nvr', B, w_*d)
        z += s_*y/np.maximum(np.linalg.norm(y, axis=2, keepdims=True), 1e-300)
        done = np.abs(z-y).max() < 1e-9
        y = z
        if done:
            break
    f = (2*w_[..., 0]*np.linalg.norm(np.einsum('ev,nvr->ner', B, y), axis=2)).sum(1)
    f += 2*(s_[..., 0]*np.linalg.norm(y, axis=2)).sum(1)-(y**2).sum((1, 2))
    return y[f.argmax()]


def center(s, dim):
    y = approx([1]*9, s, dim)
    a = y[2]/np.linalg.norm(y[2])            # vertex 2 on axis 1
    b = y[4]-(y[4] @ a)*a
    q = [a, b/np.linalg.norm(b)]             # vertex 4 in the 12-plane
    if dim == 3:
        q.append(np.cross(*q))
    y = y @ np.array(q).T
    y[2, 1:] = 0
    y[4, 2:] = 0
    drop = {2*dim+1} if dim == 2 else {2*dim+1, 2*dim+2, 4*dim+2}
    keep = [i for i in range(6*dim) if i not in drop]
    mid = np.vectorize(lambda x: (x.a+x.b)/2**(P+1))
    for _ in range(6):                       # Newton steps
        F, J = system([[I.of(float(x)) for x in r] for r in y], terms([1]*9, s), dim, True)
        F, J = mid(np.array(F, object)).ravel(), mid(np.array(J, object))
        step = np.linalg.solve(J[np.ix_(keep, keep)], F[keep])
        y.reshape(-1)[keep] -= step
    assert np.abs(step).max() < 1e-12
    return y.tolist()


if __name__ == "__main__":
    data = {"core": center([0]*6, 3),
            "pendants": {f"{x},{y}": center([0, 0, x, 0, y, 0], 2)
                         for x in range(21) for y in range(13) if x+y}}
    Path(__file__).with_name("pd_centers.json").write_text(json.dumps(data, separators=(",", ":"))+"\n")
