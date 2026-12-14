from itertools import product
from math import gcd, isqrt, prod
from functools import reduce
from collections import defaultdict
import json

def norm(z):
    x,y=z; return x*x-x*y+y*y
def norm2(z):
    x,y=z; return (x*x+y*y+(x-y)**2)//2
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def mul(a,b):
    x,y=a; u,v=b; return x*u-y*v,x*v+y*u-y*v
def scale(k,z): return k*z[0],k*z[1]
def conj(z): return z[0]-z[1],-z[1]
def disk(t):
    R=isqrt(2*t)+1
    return [z for z in product(range(-R,R+1),repeat=2) if norm(z)<=t]
def factor(p):
    R=isqrt(2*p)+1
    return next(z for z in product(range(1,R+1),repeat=2) if norm(z)==p)
def nearest(x,p): return (1 if x>=0 else -1)*((2*abs(x)+p)//(2*p))
def plus(xs): return reduce(add,xs,(0,0))

def experiment(ps,k,t,mode,centered):
    r=isqrt(len(ps)); assert r*r==len(ps) and 2*k-1<=min(ps)
    T=list(range(1,k+1)) if mode=='positive' else list(range(-k+1,k,2))
    assert len(T)==k and all(v%p for v in T for p in ps)
    D=sorted({x-y for x,y in product(T,repeat=2)})
    assert len(D)==2*k-1
    W=disk(t); WD={sub(y,x) for x,y in product(W,repeat=2)}
    gs=list(map(factor,ps)); H=reduce(mul,gs,(1,0)); P=prod(ps)
    es=[reduce(mul,gs[:i]+gs[i+1:],(1,0)) for i in range(len(ps))]
    assert norm(H)==P and all(norm(e)==P//p for e,p in zip(es,ps))
    roots=[(-x*pow(y,-1,p))%p for (x,y),p in zip(gs,ps)]
    def tag(z): return tuple((z[0]+r0*z[1])%p for r0,p in zip(roots,ps))
    assert all((r0*r0+r0+1)%p==0 and (2*r0+1)%p for r0,p in zip(roots,ps))
    assert all(tuple(i==j for j in range(len(ps)))==tuple(v!=0 for v in tag(e)) for i,e in enumerate(es))
    def center(a): return sub(a,mul(H,tuple(nearest(v,P) for v in mul(a,conj(H))))) if centered else a
    def side(rows):
        out=[]
        for j in range(r):
            free=[i for i in range(r*r) if (i//r if rows else i%r)!=j]
            bases=[center(plus(scale(v,es[i]) for i,v in zip(free,vs))) for vs in product(T,repeat=len(free))]
            assert len(set(map(tag,bases)))==len(bases)
            out.append([add(a,mul(H,w)) for a,w in product(bases,W)])
        return out
    A,B=side(True),side(False); AA={a for cell in A for a in cell}; BB={b for cell in B for b in cell}
    n=r*k**(r*(r-1))*len(W)
    assert len(AA)==len(BB)==n and AA.isdisjoint(BB)
    R2=max(map(norm,AA|BB)); assert R2<P*P
    if mode=='symmetric': assert {scale(-1,z) for z in AA}==AA and {scale(-1,z) for z in BB}==BB
    labels=set(); vectors=set(); cosets=set(); per_pair=[]; edges=0
    expected=k**(2*(r-1))*(2*k-1)**((r-1)**2)
    for i,j in product(range(r),repeat=2):
        local={sub(b,a) for a,b in product(A[i],B[j])}
        edges+=len(A[i])*len(B[j]); LL={norm(z) for z in local}; tags=set(map(tag,local))
        assert len(tags)==expected and all(norm2(z)==norm(z) for z in local)
        assert all(l>0 and l%ps[i*r+j]==0 for l in LL)
        if not centered:
            coefficients=[]
            for u,v in product(range(r),repeat=2):
                coefficients.append([0] if (u,v)==(i,j) else T if u==i else [-x for x in T] if v==j else D)
            predicted={add(plus(scale(c,e) for c,e in zip(cs,es)),mul(H,w)) for cs,w in product(product(*coefficients),WD)}
            assert len(predicted)==expected*len(WD) and predicted==local
        vectors.update(local);labels.update(LL);cosets.update(tags)
        per_pair.append((len(local),len(LL),len(tags)))
    assert reduce(gcd,labels)==1 and all(any(l%p==0 for l in labels) for p in ps)
    assert edges==n*n
    return dict(ps=ps,r=r,k=k,t=t,mode=mode,centered=centered,n=n,edges=edges,P=P,R2=R2,K=len(labels),vectors=len(vectors),cosets=len(cosets),sum_labels=sum(labels),sum_squares=sum(l*l for l in labels),per_pair=per_pair,expected_pair_cosets=expected,expected_aligned_vectors=expected*len(WD),unit_symmetric=(mode=='symmetric'))

def compact(n):
    points=sorted(disk(4*n),key=lambda z:(norm(z),z))[:2*n]
    return len({norm(sub(b,a)) for a,b in product(points[::2],points[1::2])})

if __name__=='__main__':
    results=[]
    specs=[([7,13,43,61],2,1),([7,13,43,61],4,1),([7,19,103,127],4,4),([7,13,19,43,61,73,127,157,181],2,1)]
    for ps,k,t in specs:
        for mode,centered in product(['positive','symmetric'],[False,True]):
            x=experiment(ps,k,t,mode,centered);results.append(x)
            print(x['r'],k,t,mode,centered,'n',x['n'],'K',x['K'],'vectors',x['vectors'],'cosets',x['cosets'],flush=True)
    controls={n:compact(n) for n in sorted({x['n'] for x in results})}
    assert all(x['K']>controls[x['n']] for x in results)
    out={'classification':'RESEARCH_ONLY','results':results,'controls':controls,'summary':{'configurations':len(results),'edges':sum(x['edges'] for x in results),'aligned_pair_checks':sum(len(x['per_pair']) for x in results if not x['centered']),'cosets':sum(x['cosets'] for x in results)}}
    print('SUMMARY',out['summary'],'controls',controls)
    with open('/tmp/w32_sync_progressions.json','w') as f:json.dump(out,f,separators=(',',':'))
