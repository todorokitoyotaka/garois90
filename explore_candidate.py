"""Numerical (not rigorous) test of the 6-vertex core in PN.md section 5."""
import itertools, numpy as np, time
from functools import lru_cache
from multiprocessing import Pool
from explore_cores import F, tw3, may_be_positive
E0=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,4),(3,4),(2,5),(4,5)]
def gap(v,E,**k):
    if v<4 or not (tw3(v,E) or may_be_positive(v,E)): return 0.
    return F(v,E,3,**k)-F(v,E,2,**k)
def build(a):
    part,i,j,ri,rj,d=a
    n=max(part)+1; E=[(part[x],part[y]) for x,y in E0]+[(part[i],part[j])]*d
    E=[e for e in E if e[0]!=e[1]]
    for c,r in ((part[i],ri),(part[j],rj)):
        for _ in range(r): E.append((c,n)); n+=1
    return n,E
def g(a): return gap(*build(a),n=40,it=6000)
def trees(n):
    for c in itertools.product(range(n),repeat=n-2):
        deg=[1+c.count(i) for i in range(n)]; T=[]
        for x in c:
            l=min(i for i in range(n) if deg[i]==1); T.append((l,x)); deg[l]-=1;deg[x]-=1
        T.append(tuple(i for i in range(n) if deg[i]==1)); yield T
def parts(T):
    out=set()
    for m in range(1,32):
        lab=list(range(6))
        for b in range(5):
            if m>>b&1:
                x,y=lab[T[b][0]],lab[T[b][1]]; lab=[x if q==y else q for q in lab]
        k={}; out.add(tuple(k.setdefault(q,len(k)) for q in lab))
    return out
if __name__=='__main__':
    t=time.time(); TT=[(T,parts(T)) for T in trees(6)]
    allp=sorted(set().union(*[p for _,p in TT]))
    with Pool(5) as p:
        G=dict(zip(allp,p.map(g,[(q,0,1,0,0,0) for q in allp],chunksize=4)))
        ok=[(T,P) for T,P in TT if all(G[q]<1e-6 for q in P)]
        print('H gap',g((tuple(range(6)),0,1,0,0,0)),'partitions',len(allp),'positive',sum(x>=1e-6 for x in G.values()),'trees ok',len(ok),f'{time.time()-t:.0f}s',flush=True)
        idp=tuple(range(6)); L=[(r,s,d) for r in range(4) for s in range(4) for d in range(2) if r+s+d]
        A=[(idp,i,j,*l) for i,j in itertools.combinations(range(5),2) for l in L]
        R=dict(zip(A,p.map(g,A,chunksize=4)))
        good=[(i,j) for i,j in itertools.combinations(range(5),2) if all(R[(idp,i,j,*l)]<1e-6 for l in L)]
        print('pairs flat with loads<=3',good,f'{time.time()-t:.0f}s',flush=True)
        L2=[(r,s,d) for r in range(3) for s in range(3) for d in range(2)]
        need=sorted({(q,i,j,*l) for T,P in ok for q in P for i,j in good for l in L2}) if ok and good else []
        need=[a for a in need if len(set(a[0]))>=4]
        print('contracted+loaded cases',len(need),flush=True)
        if need and len(need)<9000:
            R2=dict(zip(need,p.map(g,need,chunksize=8)))
            fin=[(T,ij) for T,P in ok for ij in good if all(R2.get((q,*ij,*l),0)<1e-6 for q in P for l in L2)]
            print('usable (tree,pair)',len(fin),fin[:3],f'{time.time()-t:.0f}s')
    # dual certificate for H itself: M = I - L(1/d) must be PSD with nullity 3
    B=np.zeros((9,6))
    for k,(a,b) in enumerate(E0): B[k,a]=1;B[k,b]=-1
    from scipy.optimize import root
    rng=np.random.default_rng(0); best=None
    for _ in range(30):
        y=rng.normal(size=(6,3))*2
        for _ in range(20000):
            d=B@y; z=B.T@(d/np.linalg.norm(d,axis=1,keepdims=True))
            if np.abs(z-y).max()<1e-15: break
            y=z
        if best is None or (y**2).sum()>(best**2).sum(): best=y
    y=best; d=B@y; l=np.linalg.norm(d,axis=1); M=np.eye(6)-B.T@np.diag(1/l)@B
    iu=np.triu_indices(3); q=np.array([np.outer(x,x)[iu]*np.where(iu[0]==iu[1],1,2) for x in d/l[:,None]])
    print('certificate: residual',np.abs(M@y).max(),'eig M',np.linalg.eigvalsh(M).round(9),
          'sing Y',np.linalg.svd(y-0)[1].round(5),'edge-direction rank margin',np.linalg.svd(q)[1][-1].round(5))
    best2=max(F(6,E0,2,n=400,it=20000,seed=s) for s in range(5))
    print('F3',(y**2).sum(),'F2 from 2000 starts',best2,'gap/(4p^2)',((y**2).sum()-best2)/4/81)
