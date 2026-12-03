"""Asymptotic prime-support constant via LP for uneven-height periodic columns."""
from functools import lru_cache
from math import gcd
from fractions import Fraction
import random, sys, json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

@lru_cache(None)
def units(q):
    return [u for u in range(1,q+1) if gcd(u,q)==1]

def orbit(q,r):
    return [sum(1<<((a*u+t)%q) for a in r) for u in units(q) for t in ([0] if q%2 else [0,q//2])]

def lp(q, r, certify=False):
    r=tuple(r)
    l=len(r)
    u=units(q)
    ij= [(i,j) for i in range(l) for j in range(i,l)]
    dtype=np.float64
    row,col,val=[],[],[]
    rr=0
    for h,u0 in enumerate(u):
        v=pow(u0,-1,q)
        for i,j in ij:
            b=(r[i]+r[j])*v % q or q
            row.extend([rr]*3)
            col.extend([i,j,l+h])
            val.extend([1,1,-b])
            rr+=1
    a=coo_matrix((val,(row,col)),shape=(rr,l+len(u))).tocsr()
    c=np.r_[np.zeros(l),np.ones(len(u))]
    e=np.r_[np.ones(l),np.zeros(len(u))][None,:]
    out=linprog(c,A_ub=a,b_ub=np.zeros(rr),A_eq=e,b_eq=np.ones(1),bounds=(0,None),method="highs")
    if not out.success:
        raise RuntimeError(out.message)
    if certify:
        prices=[Fraction(0)]*l
        costs=[Fraction(0)]*len(u)
        for k, y0 in enumerate(out.ineqlin.marginals):
            if abs(y0)<1e-11:
                continue
            y=Fraction(float(-y0)).limit_denominator(10**8)
            if y<0: raise ArithmeticError("negative dual")
            h,pair=divmod(k,len(ij))
            i,j=ij[pair]
            b=((r[i]+r[j])*pow(u[h],-1,q))%q or q
            costs[h] += b*y
            prices[i]+=y
            prices[j]+=y
        bound=q*min(prices)/(2*len(u)*max(max(costs),Fraction(1)))
        if bound < 1:
            raise ArithmeticError((q,r,bound,out.fun))
    w=out.x[:l]
    return q*out.fun/(2*len(u)), [Fraction(float(x)).limit_denominator(10**7) for x in w]

def exact(q,r,w):
    den=2*len(units(q))*sum(w)
    res=0
    for u in units(q):
        v=pow(u,-1,q)
        res+=max((w[i]+w[j])/((v*(a+b))%q or q) for i,a in enumerate(r) for j,b in enumerate(r))
    return q*res/den

def exhaustive(q):
    done=set(); best=99; num=0
    for mask in range(1,1<<q):
        if mask in done: continue
        r=[a for a in range(q) if mask>>a &1]
        done.update(orbit(q,r))
        val,w=lp(q,r,certify=True); num+=1
        if val<best-1e-9:
            best=val
            print(json.dumps([q,round(val,10),r,list(map(str,w)),str(exact(q,r,w))]),flush=True)
    print("DONE",q,"orbits",num,"masks",len(done),"lowerBoundExactlyCertified",1,"estimatedMinimum",best,flush=True)
if __name__=="__main__":
    for q in map(int,sys.argv[1:]): exhaustive(q)
