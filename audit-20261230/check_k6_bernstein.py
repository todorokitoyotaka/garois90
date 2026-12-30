"""Independent integer/Bernstein check of the K6 two-point certificates.

Needs NumPy only. No floating point, no imports from the original verifier.
H is the upper triangle of each corrected block in verify_k6.py, row by row.
Integers stand for millionths. Pairs stand for x + y sqrt(m).
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, isqrt, lcm, prod
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O")

H = {
    3: [[142833,-11550,2701],
        [(Q(58429,20000),Q(-5,4)), -282817,121692],
        [237616,(Q(846799,1500000),Q(-17,36)),52772],
        [(Q(206459,125000),Q(-7,6))]],
    2: [[171025,-18717,-11068,17840,-7135,5326],
        [1384109,(Q(-6394487,3000000),Q(26,27)),61682,363985,-91085,27035],
        [370856,(Q(-10691589,4000000),Q(13,9)),7908,80584,
         (Q(43429447,36000000),Q(-151,216)),679],
        [141077,(Q(-1262159,2000000),Q(23,72)),43081],
        [38027,(Q(-6346441,9000000),Q(85,216)),14737],
        [(Q(-1828001,3000000),Q(19,54))]]
}
# Coefficients of twice the Legendre (3D) or Chebyshev (2D) polynomial.
Z = {3: [[2],[0,2],[-1,0,3],[0,-3,0,5]],
     2: [[2],[0,2],[-2,0,4],[0,-6,0,8],[2,0,-16,0,16],[0,10,0,-40,0,32]]}
DEN = 108_000_000
P_SCALE = 10*DEN
CONTACTS = {3: [0,-2], 2: [1,-1,-2]}  # twice the angular coordinate t


def plus(u,v):
    return u[0]+v[0], u[1]+v[1]


def scale(c,u):
    return c*u[0], c*u[1]


def times(u,v,m):
    x,y = u
    a,b = v
    return x*a+m*y*b, x*b+y*a


def positive(u,m):
    x,y = u
    if y == 0:
        return x > 0
    if y > 0:
        return x >= 0 or m*y*y > x*x
    return x > 0 and x*x > m*y*y


def entries(block,m):
    """Certify each leading principal minor by determinant expansion."""
    n = {1:1, 3:2, 6:3}[len(block)]
    mat = {}
    for (i,j), v in zip(((i,j) for i in range(n) for j in range(i,n)),block):
        x,y = (Q(v,10**6),Q(0)) if isinstance(v,int) else v
        assert (x*DEN).denominator == (y*DEN).denominator == 1
        mat[i,j] = mat[j,i] = (int(x*DEN),int(y*DEN))
    for size in range(1,n+1):
        det = (0,0)
        for perm in permutations(range(size)):
            parity = sum(perm[i]>perm[j] for i in range(size) for j in range(i+1,size))
            term = ((-1)**parity,0)
            for i,j in enumerate(perm):
                term = times(term,mat[i,j],m)
            det = plus(det,term)
        assert positive(det,m), "kernel block not positive definite"
    return mat


def polynomial(r):
    """Build P_SCALE * P directly from the kernel, summing ordered matrix entries."""
    m = 5-r
    p = {}
    def add(e,u):
        p[e] = plus(p.get(e,(0,0)),u)
    # 10 lambda (a²+b²+2)/5
    two_lambda = (1,2) if r==3 else (2,1)
    for e,c in [((2,0,0),1), ((0,2,0),1), ((0,0,0),2)]:
        add(e,scale(c*DEN,two_lambda))
    for k,block in enumerate(H[r]):
        for (i,j),v in entries(block,m).items():
            # Only the zeroth harmonic has the extra factor 1-radius² here.
            offsets = (0,1) if k==0 else (0,)
            for h,l in product(offsets,repeat=2):
                a,b = k+2*(i+h), k+2*(j+l)
                w = scale(-(-1)**(h+l),v)
                add((a+b,0,0),w)
                add((0,a+b,0),w)
                for t,c in enumerate(Z[r][k]):
                    add((a,b,t),scale(5*c,w))
    return {e:v for e,v in p.items() if v!=(0,0)}


def squared_gap(r):
    p = polynomial(r)
    f = {}
    for (a,b,t),x in p.items():
        for (i,j,k),y in p.items():
            e = a+i,b+j,t+k
            f[e] = plus(f.get(e,(0,0)),times(x,y,5-r))
    for e,c in [((2,0,0),-1),((0,2,0),-1),((1,1,1),2)]:
        f[e] = plus(f.get(e,(0,0)),(c*P_SCALE**2,0))
    # Exact zero and stationarity at (1,1,t); t=-1 has an inward derivative.
    assert positive(p[0,0,0],5-r)
    for z in CONTACTS[r]:
        t = Q(z,2)
        for axis in (None,0,1,2):
            u = (0,0)
            for e,v in f.items():
                multiplier = 1 if axis is None else e[axis]
                if multiplier:
                    u = plus(u,scale(multiplier*t**(e[2]-(axis==2)),v))
            if axis==2 and z==-2:
                assert positive(u,5-r)
            else:
                assert u==(0,0)
    return f


def basis(n,angular):
    """Integer matrix transforming powers on [0,67/50] or [-1,1] to Bernstein form."""
    rows = []
    for i in range(n+1):
        row = []
        for k in range(n+1):
            if angular:  # (u-(1-u))^k elevated to degree n
                x = sum((-1)**(k-j)*comb(i,j)*comb(n-i,k-j) for j in range(k+1))
                row.append(Q(x,comb(n,k)))
            else:
                row.append(Q(comb(i,k),comb(n,k))*Q(67,50)**k)
        rows.append(row)
    den = lcm(*(x.denominator for row in rows for x in row))
    return np.array([[int(x*den) for x in row] for row in rows],dtype=object)


def root_box(r):
    f = squared_gap(r)
    shape = tuple(max(c)+1 for c in zip(*f))
    v = np.zeros((*shape,2),dtype=object)
    for e,pair in f.items():
        v[e] = pair
    for i,n in enumerate(shape):
        v = np.moveaxis(np.tensordot(basis(n-1,i==2),v,axes=(1,i)),0,i)
    # A common positive scaling is immaterial. Enclose the radical by integer sqrt.
    unit = 1 << 256
    lower = isqrt((5-r)*unit**2)
    a,b = v[...,0],v[...,1]
    x = a*unit + b*lower
    y = x+b
    shift = max(abs(z) for z in (*x.flat,*y.flat)).bit_length()-57
    assert shift > 0
    lo = np.minimum(x,y) >> shift
    hi = -((-np.maximum(x,y)) >> shift)
    # Midpoints and two differences below stay within signed int64.
    assert lo.min() >= -(1<<58) and hi.max() <= (1<<58) and (lo<=hi).all()
    return lo.astype(np.int64), hi.astype(np.int64)

def bisect(lo,hi,axis):
    """de Casteljau at 1/2. Negate upper bounds so both directed roundings use floor."""
    w = np.stack([np.moveaxis(lo,axis,0), -np.moveaxis(hi,axis,0)],axis=1)
    left,right = np.empty_like(w),np.empty_like(w)
    for i in range(len(w)):
        left[i],right[-1-i] = w[0],w[-1]
        if len(w)>1:
            w = (w[1:]+w[:-1]) >> 1
    for v in (left,right):
        yield np.moveaxis(v[:,0],0,axis), np.moveaxis(-v[:,1],0,axis)


def derivative(bounds,axis):
    lo,hi = bounds
    n = lo.shape[axis]-1
    l,h = np.moveaxis(lo,axis,0), np.moveaxis(hi,axis,0)
    return (np.moveaxis(l[1:]-h[:-1],0,axis),
            np.moveaxis(h[1:]-l[:-1],0,axis)), n


def local(lo,hi,endpoint):
    """Bound Hessian in box coordinates and check all interval vertices for PD."""
    if endpoint:
        dt,_ = derivative((lo,hi),2)
        if dt[0].min() <= 0:
            return False
        lo,hi = lo[:,:,0],hi[:,:,0]
    dims = 2 if endpoint else 3
    ranges = []
    for i,j in ([(0,0),(1,1),(0,1)] + ([] if endpoint else [(0,2),(1,2),(2,2)])):
        d,n = derivative((lo,hi),i)
        (l,h),m = derivative(d,j)
        ranges.append((n*m*int(l.min()), n*m*int(h.max())))
    for a,b,c,*rest in product(*ranges):
        if a<=0 or a*b<=c*c:
            return False
        if rest:
            d,e,f = rest
            if (a*b-c*c)*f+2*c*d*e-a*e*e-b*d*d<=0:
                return False
    return True


def verify(r):
    stats = Counter()
    # Each coordinate interval is [i/n,(i+1)/n] in unit-cube coordinates.
    def visit(lo,hi,box,depth):
        assert depth<90, "unresolved box"
        stats["max_depth"] = max(depth,stats["max_depth"])
        if lo.min()>0:
            stats["positive"] += 1
            return
        assert hi.max()>=0, "negative squared gap"
        if all(i*67 <= 50*n <= (i+1)*67 for i,n in box[:2]):
            i,n = box[2]
            for z in CONTACTS[r]:
                if 4*i <= (z+2)*n <= 4*(i+1) and local(lo,hi,z==-2):
                    stats["contact_"+str(z)] += 1
                    return
        axis = depth%3
        i,n = box[axis]
        for side,(a,b) in enumerate(bisect(lo,hi,axis)):
            child = box.copy()
            child[axis] = (2*i+side,2*n)
            visit(a,b,child,depth+1)
    visit(*root_box(r),[(0,1)]*3,0)
    assert all(stats["contact_"+str(z)]>0 for z in CONTACTS[r])
    print("K6",r,dict(stats),flush=True)
    return stats


if __name__=="__main__":
    for dim in (3,2):
        verify(dim)
