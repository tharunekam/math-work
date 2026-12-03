"""LP exploration of interval-use bounds for universal aligned rank-3 windows."""
from collections import Counter
from bisect import bisect_left,bisect_right
from functools import cache
from itertools import accumulate
from math import isqrt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,csr_matrix
from height3_coarse import res,sep
from height3_windows import patterns

@cache
def cardtable(s):
    D=set(sep(s));vals=[d for d in range(1,20000) if d not in D for repeat in range(2)];L=[0]+list(accumulate(vals));
    # Exact lower bounds on diameter from patterns fitting unit interval coordinates.
    sz=1024;smallmin=[sz]*20
    for p in patterns(min(s,12),sz):smallmin[len(p)]=min(p[-1],smallmin[len(p)])
    @cache
    def K(width):
        if width<1:return 0
        k=(1+isqrt(1+16*(width-1)))//2
        # A mask-free interval of length at most 1024 has known local list maxima.
        for t in range(2,9):
            dm=smallmin[t]
            if dm:
                # every consecutive t-tuple spans at least dm
                k=min(k,(t-1)*((width-1)//dm)+t-1)
        for h in range(1,100):
            b=h*(h+1)//2;lim=b*(width-1);idx=bisect_right(L,lim)-1
            if idx+1>=len(L):continue
            k=min(k,(idx+b)//h if k>=h else k)
        return k
    return K

def bound(s,W):
    ev=Counter()
    for e in res(s):ev[-e]+=1;ev[W-e]-=1
    v=sorted(ev);bounds=[];weights=[];w=0
    for x,y in zip(v,v[1:]):
        w+=ev[x]
        if w:
            bounds.append((x,y));weights.append(w)
    K=cardtable(s);n=len(weights);rr=[];cc=[];vv=[];rhs=[]
    # Variables are cumulative site counts X_j. Interval operator has only two entries per row.
    for i,(x,_) in enumerate(bounds):
        for j in range(i,n):
            v=K(bounds[j][1]-x);r=len(rhs);rr.append(r);cc.append(j);vv.append(1)
            if i:rr.append(r);cc.append(i-1);vv.append(-1)
            rhs.append(v)
        if i:
            r=len(rhs);rr.extend([r,r]);cc.extend([i-1,i]);vv.extend([1,-1]);rhs.append(0)
    A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),n)).tocsr();c=np.r_[np.diff(weights),-weights[-1]]
    ans=linprog(c,A_ub=A,b_ub=rhs,bounds=(0,None),method='highs');return -ans.fun,n,len(rhs)
if __name__=='__main__':
    import sys
    s,W=map(int,sys.argv[1:]);print(s,W,bound(s,W),flush=True)
