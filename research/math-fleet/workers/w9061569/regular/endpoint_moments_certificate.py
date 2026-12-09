"""Standalone exact 44-vertex endpoint moment certificate; Python 3 + numpy."""
import itertools as it
import numpy as np

n=44
X=np.repeat([0,1,2,5],11)
Y=np.tile(np.arange(11),4)
C=((Y[:,None]+Y[None,:]-X[:,None]*X[None,:])%11==0).astype(np.int64)
for p,q in [(1,21),(28,37)]:
    assert C[p,q] and not C[p,p] and not C[q,q]
    C[p,q]=C[q,p]=0
    C[p,p]=C[q,q]=1
B=C@C
assert (C==C.T).all() and (C.sum(axis=1)==4).all()
assert (B.diagonal()==4).all() and (B-4*np.eye(n,dtype=int)).max()<=1
Z=C.reshape(n,4,11).sum(axis=2)-1
assert (Z.T@Z==np.array([[2,-2,0,0],[-2,2,0,0],[0,0,2,-2],[0,0,-2,2]])).all()
def F(s,t):
    a,r=divmod(t,s)
    return s*a*a+(2*a+1)*r
for s in range(1,n):
    t=4*s;a,r=divmod(t,n)
    assert min(F(s,u)+F(n-s,t-u) for u in range(0,min(t,s*(s-1))+1,2) if t-u<=s*(n-s))==F(n,t)+2*int(r==0 and (a*s)%2==1)
cols=[tuple(map(int,np.flatnonzero(C[:,i]))) for i in range(n)]
masks=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in C]
def search(d):
    found=[]
    def rec(d,avail,chosen):
        best=None
        for r,v in enumerate(d):
            if v==0: continue
            opts=masks[r]&avail;c=opts.bit_count()
            if c<v:return
            score=c if v==1 else c*(c-1)//2
            if best is None or score<best[0]:best=(score,opts,v)
        if best is None:found.append(chosen);return
        _,opts,v=best
        for js in it.combinations([i for i in range(n) if opts>>i&1],v):
            dd=d.copy();aa=avail;cc=chosen
            for j in js:
                cc|=1<<j
                for t in cols[j]:dd[t]-=1
            if min(dd)<0:continue
            for t in set(t for j in js for t in cols[j]):
                if dd[t]==0:aa&=~masks[t]
            rec(dd,aa,cc)
    avail=(1<<n)-1
    for r,v in enumerate(d):
        if v==0:avail&=~masks[r]
    rec(d,avail,0)
    return found
assert not search([1]*n)
sol=[]
for p,q in it.permutations(range(n),2):
    d=[1]*n;d[p]=2;d[q]=0
    for x in search(d):sol.append((x,p,q))
assert len(sol)==4 and {x for x,p,q in sol}=={((1<<11)-1)<<(i*11) for i in range(4)}
forced={}
for i,j,expected,counts in [(0,1,(21,1),[79,30,3,1]),(2,3,(37,28),[79,37,2,1])]:
    S=range(i*11,(i+1)*11);T=range(j*11,(j+1)*11)
    w=B[:,S].sum(axis=1)-4
    assert w@w==8
    pairs=[(p,q) for p,q in it.product(S,T) if B[p,q]==0]
    seen=[len(pairs)];P=B.copy();v=w.copy()
    for m in range(2,5):
        P=P@B;v=B@v
        pairs=[(p,q) for p,q in pairs if P[p,p]+P[q,q]-2*P[p,q]==w@v]
        seen.append(len(pairs))
    assert seen==counts
    orient=[(p,q) for x,y in pairs for p,q in [(x,y),(y,x)] if w[p] in (0,-1) and w[q]==-w[p]]
    assert orient==[expected]
    forced[expected[0]]=set(np.flatnonzero(w==1))
    forced[expected[1]]=set(np.flatnonzero(w==-1))
assert forced[21]&forced[28]=={43} and B[21,28]==0
print("Exact regular 44-vertex certificate verified")
