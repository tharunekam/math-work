"""Upper bounds for a translate-independent aligned h=3 window."""
import argparse
from itertools import combinations_with_replacement
import numpy as np
from functools import cache
from height3_windows import patterns,diffs

def weightblocks(s,W,d,shift):
    residual={sum(ls) for k in range(3) for ls in combinations_with_replacement([1<<i for i in range(s+1)],k)}
    keys={j for e in residual for j in range((shift-e)//d,(shift-e+W-1)//d+1)}
    ks=sorted(keys); ix={j:i for i,j in enumerate(ks)}
    a=np.zeros((len(ks),d+1),dtype=np.int16)
    for e in residual:
        l=shift-e;hi=l+W
        for j in range(l//d,(hi-1)//d+1):
            k=ix[j];a[k,max(l-j*d,0)]+=1;a[k,min(hi-j*d,d)]-=1
    return np.cumsum(a[:,:-1],axis=1,dtype=np.int32)

@cache
def data(s,d):
    s=min(s,d.bit_length()+1); pats=patterns(s,d);allowed=set(range(1,d))-diffs(s)
    # sorted cutoffs for pair budgets, tiered price across short differences
    cuts=tuple(sorted(set(i for i in (128,256,512,d) if i<=d)))
    caps=[2*len([z for z in allowed if z<c]) for c in cuts]
    return pats,cuts,caps

def estimate(s,W,d,shift):
    A=weightblocks(s,W,d,shift);nb=len(A);pats,cuts,caps=data(s,d)
    classes={}
    for pat in pats:
        end=d-pat[-1]
        val=sum(A[:,t:t+end] for t in pat).max(axis=1)
        ds=[b-a for i,a in enumerate(pat) for b in pat[i+1:]]
        key=(len(pat),)+tuple(sum(z<c for z in ds) for c in cuts)
        if key not in classes:classes[key]=val
        else:np.maximum(classes[key],val,out=classes[key])
    cl=list(classes);V=np.stack([classes[c] for c in cl]);D=np.array([c[1:] for c in cl]);bound=10**9;best=()
    from scipy.optimize import linprog
    # minimize sum of block maxima plus pair prices; floating point only proposes prices.
    # Verify the rounded prices using integer arithmetic below, including empty patterns.
    nc=len(cl); nvar=len(cuts)+nb
    from scipy.sparse import csr_matrix, hstack, eye, vstack, kron
    M=hstack([-csr_matrix(np.repeat(D,nb,axis=0)),-kron(np.ones((nc,1)),eye(nb))],format='csr')
    cost=np.r_[caps,np.ones(nb)]
    result=linprog(cost,A_ub=M,b_ub=-V.ravel(),bounds=(0,None),method='highs')
    if not result.success:raise ArithmeticError(result.message)
    for den in (1,16,256):
        p=np.maximum(0,np.rint(den*result.x[:len(cuts)]).astype(np.int64));scores=den*V-(D@p)[:,None]
        ub=(int(p@np.array(caps))+int(np.maximum(0,np.max(scores,axis=0)).sum()))//den
        if ub<bound:bound=ub;best=(list(p),den)
    return bound,best,nb

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('s',type=int);p.add_argument('W',type=int);p.add_argument('d',type=int);p.add_argument('--shift',type=int,default=0);a=p.parse_args();print(a.s,a.W,a.d,estimate(a.s,a.W,a.d,a.shift))
