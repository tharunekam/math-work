"""Enumerate bounded square deformations when the cut system admits square scaling."""
from collections import Counter,defaultdict
from itertools import chain
from math import gcd,isqrt
import numpy as np
import sympy as sp
from asqas_mitm import coefficients,sums
from balance import check_box


def periodic_network(topology, cap, stats):
    topo,basis,b,C,den,L,c=topology
    assert c==0
    ribs,nx,ny=topo[:3]
    m=len(ribs);d=len(basis)
    lim=isqrt(sum(k*(k+1) for k in range(cap-m+1,cap+1)))
    low=isqrt(m*(m+1)*(m+2)//3-1)+1
    assert max(abs(int(v)) for v in C)*d*(lim+1)<2**62
    # Choose one cut whose position on the squared source has largest denominator.
    const=[int(v) for v in C*sp.Matrix([b[i] for i in basis])]
    j=min(range(d),key=lambda i:gcd(den,const[i]))
    g=gcd(den,const[j]);period=den//g
    inv=pow(const[j]//g,-1,period) if period>1 else 0
    def embed(vals):
        v=[0]*m
        for i,x in zip(basis,vals):v[i]=int(x)
        return v
    anchor=embed(list(C.row(j)))
    constraints=[(None,L),(g,anchor)]
    for seed in (3,11):
        w=[(seed*(i+1)**2+7*i**3+19*seed*i)%53-26 for i in range(d)]
        z=embed(list(sp.Matrix([w])*C));rhs=sum(a*v for a,v in zip(w,const))
        mod=g*gcd(den,rhs*period)
        rr=[(g*a-rhs*inv*z0)%mod for a,z0 in zip(z,anchor)]
        gg=gcd(mod,*rr)
        constraints.append((mod//gg,[v//gg for v in rr]))
    split=1+(m-1)//2
    left=[];right=[]
    for mod,row in constraints:
        a=sums(row[1:split])+row[0];b2=-sums(row[split:])
        if mod is not None:a%=mod;b2%=mod
        left.append(a);right.append(b2)
    left_keys=defaultdict(list)
    for idx,key in enumerate(zip(*left)):left_keys[key].append(idx)
    right_keys=list(zip(*right))
    t1=sums(anchor[1:split])+anchor[0];t2=sums(anchor[split:])
    lo,hi,bot,top=(np.asarray(v,dtype=int) for v in zip(*ribs))
    bb=np.array([b[k] for k in basis],dtype=np.int64)
    Cnp=np.array(C.tolist(),dtype=np.int64);bits=np.arange(m,dtype=np.int64)
    for off in range(0,len(right_keys),1024):
        ids=[left_keys.get(k,()) for k in right_keys[off:off+1024]]
        sizes=[len(v) for v in ids];nc=sum(sizes)
        if not nc:continue
        stats['modular_matches']+=nc
        ii=np.fromiter(chain.from_iterable(ids),dtype=np.int64,count=nc)
        jj=np.repeat(np.arange(off,off+len(ids)),sizes)
        # Bounded chunking also handles square networks with unusually many signed balances.
        for start in range(0,nc,4096):
            I=ii[start:start+4096];J=jj[start:start+4096]
            mask=1|(I<<1)|(J<<split)
            e0=2*((mask[:,None]>>bits)&1)-1
            base=t1[I]+t2[J]
            for factor in (1,-1):
                e=e0*factor
                rem=((base//g)%period*inv*factor)%period
                rem+=((low-rem+period-1)//period)*period
                for shift in range(0,lim-low+1,period):
                    s0=rem+shift
                    ok=(s0<=lim)&(s0%2==0)
                    if not ok.any():continue
                    side=s0[ok];sign=e[ok]
                    u=(sign[:,basis]-side[:,None]*bb)@Cnp.T
                    ok=(u%den==0).all(axis=1)
                    if not ok.any():continue
                    v=u[ok]//den;sign=sign[ok];side=side[ok]
                    stats['integer_cuts']+=len(side)
                    zero=np.zeros(len(side),dtype=np.int64)
                    X=np.column_stack((zero,v[:,:nx],side));Y=np.column_stack((zero,v[:,nx:],side))
                    W=X[:,hi]-X[:,lo];H=Y[:,top]-Y[:,bot];K=np.minimum(W,H)
                    ok=((K>=1)&(K<=cap)&(W-H==sign)).all(axis=1)
                    ok&=(np.diff(np.sort(K,axis=1),axis=1)>0).all(axis=1)
                    ok&=(X>=0).all(axis=1)&(Y>=0).all(axis=1)
                    ok&=(X<=side[:,None]).all(axis=1)&(Y<=side[:,None]).all(axis=1)
                    ok&=(W*H).sum(axis=1)==side*side
                    for idx in np.flatnonzero(ok):
                        s=int(side[idx])
                        boxes=[(int(K[idx,q]),int(X[idx,lo[q]]),int(Y[idx,bot[q]]),int(W[idx,q]),int(H[idx,q])) for q in range(m)]
                        try:check_box(s,s,boxes)
                        except ValueError:continue
                        yield sum(1<<(k-1) for k,x,y,w,h in boxes),s,boxes
