"""Checks specific to the audited snapshot. Run with -E -B from the repo."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys
from unittest.mock import patch

import check_k6_bernstein as b

if not __debug__:
    raise SystemExit("Run without -O")

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_k6 as original
import verify_k8


def expect_rejection(f):
    try:
        f()
    except AssertionError:
        return
    raise RuntimeError("negative control unexpectedly accepted")


def check_polynomial(r):
    p,_ = original.certificate(r)
    coeff = {e:(v.x*b.P_SCALE,v.y*b.P_SCALE) for e,v in p.items() if v.x or v.y}
    assert coeff == b.polynomial(r)
    print("dimension",r,"exact matches:",len(coeff))

    # Corrupt one diagonal entry. The kernel must fail a principal-minor test.
    bad = [block[:] for block in b.H[r]]
    bad[0][0] = -1
    with patch.dict(b.H, {r:bad}):
        expect_rejection(lambda: b.polynomial(r))
    corrupt = list(original.CERT[r])
    corrupt[0] = (0,0,0,-1)
    with patch.dict(original.CERT, {r:corrupt}):
        expect_rejection(lambda: original.certificate(r))

    # Smaller lambda changes only the base quadratic. Check the antipodal pair.
    q = coeff.copy()
    for e,w in [((2,0,0),1),((0,2,0),1),((0,0,0),2)]:
        lam2 = (1,2) if r==3 else (2,1)
        q[e] = b.plus(q[e],b.scale(-w*(b.DEN//1000),lam2))
    rhs = (0,0)
    for (_,_,l),v in q.items():
        rhs = b.plus(rhs,b.scale((-1)**l,v))
    assert b.positive(b.plus((2*b.P_SCALE,0),b.scale(-1,rhs)),5-r)
    with patch.object(b,"polynomial",return_value=q):
        expect_rejection(lambda: b.squared_gap(r))
    print("negative controls rejected")


def check_transform(n,angular):
    # n+1 distinct rational arguments determine each column polynomial.
    mat = b.basis(n,angular)
    for i in range(n+1):
        t = Q(i,n)
        x = 2*t-1 if angular else Q(67,50)*t
        w = [comb(n,j)*t**j*(1-t)**(n-j) for j in range(n+1)]
        for k in range(n+1):
            assert sum(w[j]*mat[j,k] for j in range(n+1)) == mat[0,0]*x**k


def check_k8():
    varying = [col for col in verify_k8.partitions(4) if max(col)]
    for k in (7,8):
        cases = [verify_k8.needed([col]) for col in varying]
        assert [v for v in cases if v is not None] == [0]
        # Four distinct core labels, only a single varying coordinate.
        assert 2*(k-1) > {7:8,8:10}[k]
        valid = sum(len(set(zip(*cols)))==4 for n in range(1,k+1)
                    for cols in combinations_with_replacement(varying,n))
        assert valid == {7:114382,8:316893}[k]
        print("k",k,"valid column multisets",valid,"m=1 cost",2*(k-1))


if __name__=="__main__":
    for dimension in (3,2):
        check_polynomial(dimension)
        shape = list(map(max,zip(*b.squared_gap(dimension))))
        for axis in (0,2):
            check_transform(shape[axis],axis==2)
        b.verify(dimension)
    check_k8()
