"""Independent blocked enumeration; keeps the first 42 good split-prime counts."""
from weighted_audit import red,add,mul,d,p0,p1,p2,k1,k2,k3,g,owner,here
import itertools
import numpy as np
import sympy as sp

def tables(p):
    x0,y0=red(p0,p);_,y1=red(p1,p);den=pow((y1-y0)%p,-1,p)
    cubes={i**3%p for i in range(p)}
    good=lambda pt:1 if pt is None else int((pt[1]-y0)*den%p in cubes)
    def span(A,B,bounds,base=None):
        pts=[]
        X=[mul(a,red(A,p),p) if red(A,p) is not None else None for a in range(-bounds[0],bounds[0]+1)]
        Y=[mul(b,red(B,p),p) if red(B,p) is not None else None for b in range(-bounds[1],bounds[1]+1)]
        for x in X:
            xx=add(x,base,p)
            for y in Y:pts.append(add(xx,y,p))
        indices={v:i for i,v in enumerate(dict.fromkeys(pts))}
        return list(indices),np.array([indices[v] for v in pts],dtype=np.int16)
    left,ix=span(k1,k2,(55,55));right,iy=span(k3,g,(55,45),red(p0,p))
    allowed=np.array([[good(add(P,R,p)) for R in right] for P in left],dtype=np.bool_)
    return allowed,ix,iy

def main():
    primes=[];data=[]
    for p in sp.primerange(7,600):
        if p%3!=1 or d%p==0:continue
        P,R=red(p0,p),red(p1,p)
        if P is None or R is None or P[1]==R[1]:continue
        primes.append(p);data.append(tables(p))
        if len(primes)==42:break
    sizes=[0]*len(primes);surv=[]
    nr=111*91
    for start in range(0,111*111,128):
        left=np.repeat(np.arange(start,min(start+128,111*111),dtype=np.int32),nr)
        right=np.tile(np.arange(nr,dtype=np.int32),len(left)//nr)
        for i,(ok,a,b) in enumerate(data):
            take=ok[a[left],b[right]]
            left,right=left[take],right[take];sizes[i]+=len(left)
            if not len(left):break
        surv.extend((A//111-55,A%111-55,B//91-55,B%91-45) for A,B in zip(left,right))
    log=(owner/'weighted_rank4_sieve.log').read_text().splitlines()[1].split()
    assert list(zip(primes,sizes))==[tuple(map(int,v.split(':'))) for v in log]
    assert [list(map(int,v)) for v in surv]==[list(map(int,r.split())) for r in (owner/'weighted_rank4_candidates.tsv').read_text().splitlines()]
    print('matched',len(primes),'successive exact prime counts over',111**3*91,'points; survivors',list(map(tuple,(map(int,v) for v in surv))))
if __name__=='__main__':main()
