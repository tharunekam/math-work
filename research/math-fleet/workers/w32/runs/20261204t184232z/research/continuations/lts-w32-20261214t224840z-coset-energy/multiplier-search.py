from itertools import product
from math import gcd, prod, isqrt
from functools import reduce
import json
from w32_sync_progressions import norm, norm2, add, sub, mul, scale, conj, disk, factor, plus

# T is centrally symmetric, so units modulo sign suffice; the full radial W is unit invariant.
UNITS=[(1,0),(0,1),(-1,-1)]
def setup(ps,bits,mode,rot):
    gs=[conj(factor(p)) if bits>>i&1 else factor(p) for i,p in enumerate(ps)]
    H=reduce(mul,gs,(1,0)); P=prod(ps)
    E=[reduce(mul,gs[:i]+gs[i+1:],(1,0)) for i in range(len(ps))]
    if mode=='equal': E=[mul(e,conj(g)) for e,g in zip(E,gs)]
    elif mode=='real': E=[(P//p,0) for p in ps]
    E=[mul(e,UNITS[u]) for e,u in zip(E,rot)]
    return H,P,E,gs

def coefficient_bases(E,r,T):
    D=sorted({a-b for a,b in product(T,repeat=2)})
    result=[]
    for i,j in product(range(r),repeat=2):
        coeff=[[0] if (u,v)==(i,j) else T if u==i else [-x for x in T] if v==j else D for u,v in product(range(r),repeat=2)]
        result.append([plus(scale(c,e) for c,e in zip(cs,E)) for cs in product(*coeff)])
    return result

def actual_points(E,H,r,T,W):
    def side(rows):
        out=[]
        for j in range(r):
            free=[i for i in range(r*r) if (i//r if rows else i%r)!=j]
            bases=[plus(scale(v,E[i]) for i,v in zip(free,vs)) for vs in product(T,repeat=len(free))]
            out.append([add(a,mul(H,w)) for a,w in product(bases,W)])
        return out
    return side(True),side(False)

def candidate(ps,k,t,mode,bits,rot,verify=False):
    r=isqrt(len(ps)); T=list(range(-k+1,k,2)); W=disk(t)
    H,P,E,gs=setup(ps,bits,mode,rot)
    A,B=actual_points(E,H,r,T,W)
    n=r*k**(r*(r-1))*len(W)
    R2=max(norm(x) for cell in A+B for x in cell)
    if R2>=P*P:return None
    WD={mul(H,sub(y,x)) for x,y in product(W,repeat=2)}
    # Complete attained differences by the proved coefficient decoder, not a norm upper envelope.
    labels=set(); vv=set() if verify else None; local_labels=[]
    for i,base in enumerate(coefficient_bases(E,r,T)):
        Z={add(a,w) for a,w in product(base,WD)}
        LL={norm(z) for z in Z}
        assert len(Z)==k**(2*(r-1))*(2*k-1)**((r-1)**2)*len(WD)
        assert 0 not in LL and all(l%ps[i]==0 for l in LL)
        labels.update(LL)
        if verify: vv.update(Z); local_labels.append(LL)
    assert reduce(gcd,labels)==1 and all(any(l%p==0 for l in labels) for p in ps)
    out=dict(ps=ps,k=k,t=t,mode=mode,bits=bits,rot=rot,n=n,P=P,R2=R2,K=len(labels))
    if verify:
        AA={a for cell in A for a in cell};BB={b for cell in B for b in cell}
        assert len(AA)==len(BB)==n and AA.isdisjoint(BB)
        assert {scale(-1,z) for z in AA}==AA and {scale(-1,z) for z in BB}==BB
        roots=[(-x*pow(y,-1,p))%p if y%p else next(a for a in range(p) if (x+a*y)%p==0 and (a*a+a+1)%p==0) for (x,y),p in zip(gs,ps)]
        assert all((rr*rr+rr+1)%p==0 for rr,p in zip(roots,ps))
        for i,e in enumerate(E):assert [(e[0]+rr*e[1])%p!=0 for rr,p in zip(roots,ps)]==[i==j for j in range(len(ps))]
        direct=set(); edges=0
        for i,j in product(range(r),repeat=2):
            LL=set()
            for a,b in product(A[i],B[j]):
                z=sub(b,a);l=norm2(z);assert l%ps[i*r+j]==0;LL.add(l);edges+=1
            assert LL==local_labels[i*r+j];direct.update(LL)
        assert direct==labels and edges==n*n
        out.update(vectors=len(vv),edges=edges,label_sum=sum(labels),label_square_sum=sum(l*l for l in labels),H=H,E=E)
    return out

def search(ps,k,t):
    r=isqrt(len(ps)); size=len(ps)
    results=[]; allc=[]; rejected=0
    for mode in ['short','equal','real']:
        best=None; start=None; cand=0
        if r==2:
            rotations=[(0,)+x for x in product(range(3),repeat=size-1)] if mode!='real' else [(0,)*size]
            bitslist=range(0,1<<size,2)
        else:
            rotations=[(0,)*size,(0,1,2,0,1,2,0,1,2)] if mode!='real' else [(0,)*size]
            bitslist=[0,42,84,170]
        for bits,rot in product(bitslist,rotations):
            x=candidate(ps,k,t,mode,bits,rot)
            if x is None: rejected+=1;continue
            allc.append(x);cand+=1
            if bits==0 and all(u==0 for u in rot):start=x
            if best is None or (x['K'],x['R2'],bits,rot)<(best['K'],best['R2'],best['bits'],best['rot']):best=x
        if best:
            z=candidate(ps,k,t,mode,best['bits'],best['rot'],True)
            assert z['K']==best['K'];z['baseline_K']=start['K'] if start else None;z['candidates']=cand;results.append(z)
            print('BEST',r,k,t,mode,z['n'],z['baseline_K'],z['K'],z['vectors'],z['R2'],z['P'],z['bits'],z['rot'],flush=True)
    return results,allc,rejected

if __name__=='__main__':
    res=[];cand=[];rejected=0
    for ps,k,t in [([7,13,43,61],2,1),([7,19,103,127],4,1),([13,31,157,181],4,4),([7,13,19,43,61,73,127,157,181],2,1)]:
        a,b,c=search(ps,k,t);res+=a;cand+=b;rejected+=c
    out=dict(classification='RESEARCH_ONLY',winners=res,candidates=cand,rejected=rejected,summary=dict(valid_candidates=len(cand),winner_replay_edges=sum(x['edges'] for x in res),winners=len(res)))
    print('SUMMARY',out['summary'],'rejected',rejected)
    with open('/tmp/w32_multiplier_search.json','w') as f:json.dump(out,f,separators=(',',':'))
