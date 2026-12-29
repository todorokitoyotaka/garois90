"""Numerical (not rigorous) search for cheaper cores, see PN.md section 5."""
import numpy as np, itertools, sys, time
from multiprocessing import Pool
def canon(v,E):
    A=np.zeros((v,v),int)
    for a,b in E: A[a,b]+=1;A[b,a]+=1
    c=[tuple(sorted(r)) for r in A.tolist()]
    for _ in range(3): c=[(c[i],tuple(sorted((A[i,j],c[j]) for j in range(v) if A[i,j]))) for i in range(v)]
    ks=sorted(set(c)); cl=[[i for i in range(v) if c[i]==k] for k in ks]
    best=None
    for p in itertools.product(*[itertools.permutations(x) for x in cl]):
        q=[i for x in p for i in x]; t=A[np.ix_(q,q)][np.triu_indices(v,1)].tobytes()
        if best is None or t<best: best=t
    return best
def grow():
    L={(4,6):{}}; need=[(v,e) for v in range(2,9) for e in range(1,11) if v-1<=e and e-v+1<=5 and 2*e-v-8<=4]
    G={(2,1):{canon(2,[(0,1)]):[(0,1)]}}
    for e in range(2,11):
        for v in range(2,9):
            if (v,e) not in need: continue
            d={}
            for E in G.get((v-1,e-1),{}).values():
                for i in range(v-1): F=E+[(i,v-1)]; d.setdefault(canon(v,F),F)
            for E in G.get((v,e-1),{}).values():
                for i,j in itertools.combinations(range(v),2): F=E+[(i,j)]; d.setdefault(canon(v,F),F)
            G[(v,e)]=d
    return G
def tw3(v,E):
    nb={i:set() for i in range(v)}
    for a,b in E: nb[a].add(b);nb[b].add(a)
    ch=True
    while ch:
        ch=False
        for x in list(nb):
            if len(nb[x])<=2:
                N=nb.pop(x)
                for u in N: nb[u].discard(x)
                if len(N)==2: a,b=N; nb[a].add(b);nb[b].add(a)
                ch=True
    return len(nb)>0
def may_be_positive(v,E):
    """Necessary for a gap: not bipartite, independence number <= v-3 (PRIOR.md section 3)."""
    nb=[0]*v
    for a,b in E: nb[a]|=1<<b;nb[b]|=1<<a
    free=lambda m: all(not(m>>i&1 and nb[i]&m) for i in range(v))
    if any(free(m) and free(~m&(1<<v)-1) for m in range(1<<v)): return False
    return max(bin(m).count('1') for m in range(1<<v) if free(m))<=v-3
def F(v,E,r,n=40,it=5000,seed=0):
    B=np.zeros((len(E),v))
    for k,(a,b) in enumerate(E): B[k,a]=1;B[k,b]=-1
    rng=np.random.default_rng(seed); y=rng.normal(size=(n,v,r))*2
    for k in range(it):
        d=np.einsum('ev,nvr->ner',B,y); d/=np.maximum(np.linalg.norm(d,axis=2,keepdims=True),1e-300)
        z=np.einsum('ev,ner->nvr',B,d)
        if k%100==99 and np.abs(z-y).max()<1e-9: break
        y=z
    return (z**2).sum((1,2)).max()
def job(a):
    v,E=a; g=F(v,E,3)-F(v,E,2)
    if g<1e-5: return (v,E,g,[])
    return (v,E,g,[(i,F(v+1,E+[(i,v)],3)-F(v+1,E+[(i,v)],2)) for i in range(v)])
if __name__=="__main__":
    t=time.time(); G=grow()
    J=[(v,E) for (v,e),d in G.items() if v>=4 and 0<=2*e-v-8<=4 for E in d.values() if tw3(v,E) or may_be_positive(v,E)]
    print('graphs',{k:len(d) for k,d in G.items() if k[0]>=4 and k[1]>=6},'to test',len(J),f'{time.time()-t:.0f}s',flush=True)
    pos=0; mn=[]
    with Pool(5) as p:
        for v,E,g,L in p.imap_unordered(job,J,chunksize=4):
            if g>=1e-5: pos+=1; mn.append((min(x for _,x in L),2*len(E)-v-8,E,round(g,5),[(i,round(x,6)) for i,x in L]))
    mn.sort(key=lambda x:x[0]); print('positive',pos,'with a killing vertex',sum(x[0]<1e-5 for x in mn),f'{time.time()-t:.0f}s')
    for x in mn[:12]: print(x)
