"""Use the full rank-three source and each fully certified rank-two opposite source."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json,sys
import numpy as np
from sympy import primerange,integer_nthroot
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'w14_cubic_trace/after10'))
from picard_t2_cross import group
from picard_corner_search import add,mul,roots,point
sys.path.insert(0,str(here.parent/'root'))
from verify_cube_witness import verify
G=[tuple(map(F,p)) for p in [(1764,17388),(3276,173124),(18396,2494044)]]
def local(gs,delta,indices,p):
    gens=[tuple(int(v.numerator*pow(v.denominator,-1,p)%p) for v in pt) for pt in gs]
    dim=len(gs);cap=max(abs(n) for ns in indices for n in ns)
    parts=[[mul(t,g,p) for t in range(-cap,cap+1)] for g in gens]
    vals={None:-1}
    if dim==3:
        head={(m,n):add(parts[0][m+cap],parts[1][n+cap],p) for m,n in product(range(-cap,cap+1),repeat=2)}
    else:head={(m,):parts[0][m+cap] for m in range(-cap,cap+1)}
    out=[]
    for ns in indices:
        P=add(head[ns[:-1]],parts[-1][ns[-1]+cap],p)
        if P not in vals:
            vals[P]=-1 if P[0]==0 else pow((P[1]-36*delta)*pow(6*P[0]%p,-1,p)%p,3,p)
        out.append(vals[P])
    return np.array(out,dtype=np.int32)
def run(r,s):
    rows=list(product(range(-r,r+1),repeat=3));cols=list(product(range(-s,s+1),repeat=2))
    primes=[int(p) for p in primerange(97,2500) if p%3==1 and 3465%p]
    data=json.loads((here/'small_cores.json').read_text())[:3]
    tables={p:local(G,3465,rows,p) for p in primes[:46]}
    for d,h,z,r1,r2,scale,g in data:
        assert g==1
        l,u,b,v=z
        # The native opposite basis is evaluated in its cube-free model.
        H=[point(F(l,h),F(b,h)),point(F(u,h),F(v,h))]
        rix=np.array([i for i,ns in enumerate(rows) if any(ns) and list(ns) not in [r1,r2]])
        cs=[ns for ns in cols if any(ns) and ns not in [(1,0),(0,1)]]
        good=[]
        for p,raw in tables.items():
            if d*h*scale%p==0:continue
            rr=raw[rix].astype(np.int64);cc=local(H,d,cs,p).astype(np.int64)
            rr=np.where(rr<0,-1,rr*pow(scale,3,p)%p)
            cc=np.where(cc<0,-1,cc*pow(h,3,p)%p)
            ok=np.zeros(p,dtype=bool);ok[[i**3%p for i in range(p)]]=True
            good.append((p,rr,cc,ok,l**3%p))
        survive=[];nc=len(cs)
        for i in range(0,len(rix),128):
            pairs=np.arange(i*nc,min(i+128,len(rix))*nc,dtype=np.int64)
            for p,R,C,test,off in good:
                x=R[pairs//nc];y=C[pairs%nc]
                pairs=pairs[(x<0)|(y<0)|test[(x+y-off)%p]]
                if not len(pairs):break
            survive.extend((rows[rix[k//nc]],cs[k%nc]) for k in pairs)
        hits=0
        for ri,ci in survive:
            k,t=[v*scale for v in roots(group(ri,G),3465)]
            w,e=[v*h for v in roots(group(ci,H),d)]
            val=k**3+w**3-l**3
            if min(w,e,k,t,val)<=0:continue
            x,yes=integer_nthroot(val.numerator,3);y,also=integer_nthroot(val.denominator,3)
            if yes and also and len(set([l,u,b,v,w,e,k,t,F(x,y)]))==9:
                raw={'kind':'additive_roots','roots':[[str(q) for q in row] for row in [(l,u,w),(b,v,e),(k,t,F(x,y))]]}
                print('FULL',verify(raw));hits+=1
        print("primitive rectangle",z,"direct rank3 cap",r,"opposite rank2 cap",s,"pairs",len(rix)*len(cs),"local survivors",len(survive),"positive grids",hits,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
