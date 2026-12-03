"""Verify accepted finite boxes independently of the adaptive box-generation sweep."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb
from pathlib import Path
import json,hashlib,time

@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def grids(g):
    grids=[]
    A=[[0]*(g+1) for _ in range(g+1)]
    B=[[0]*(g+1) for _ in range(g+1)]
    for u in range(g+1):
        for v in range(g+1):
            L=2*u+v;scale=g**(3*g)
            # Common multiplier g^(3g+2), lower put formulas at strikes 1,2.
            P0=(g-1)**L*g**(3*g+2-L)
            P1=L*(g-1)**(L-1)*g**(3*g+2-L) if L else 0
            M0=scale*(g-u)*(g-v);M1=scale*(g-u)*v
            A[u][v]=P0-M0
            B[u][v]=2*P0+P1-2*M0-M1
    for d in range(2,3*g+1):
        H=[]
        for u in range(g+1):
            row=[]
            for v in range(g+1):
                L=2*u+v
                pm=[(g-u)*(g-v),(g-u)*v,u*(g-v),u*v]
                val=g*g*(g-1)**d*C(L,d)-g**d*sum(p*C(L-j,d) for j,p in enumerate(pm))
                row.append(val)
            H.append(row)
        if any(min(row)<0 for row in H):grids.append(H)
    return (A,B),grids

def assert_upper(density,U,V):
    # The complement of an upper set is a lower set, with nondecreasing
    # row-prefix lengths as we traverse u from largest to smallest.
    z=[0]*(len(V)+1);mass=0
    for u,pu in reversed(U):
        row=[density[u][v]*pu*pv for v,pv in V]
        rowprefix=list(accumulate([0]+row));mass+=rowprefix[-1]
        z=[a+b for a,b in zip(rowprefix,accumulate(z,max))]
    assert max(z)==mass

def check():
    start=time.monotonic();root=Path(__file__).resolve().parents[1]/'root'/'finite_top'
    seen=defaultdict(int);meth=Counter();boxcnt=0;inputs={}
    for file in sorted(root.glob('boxes-g*.jsonl')):
        inputs[file.name]=hashlib.sha256(file.read_bytes()).hexdigest()
        for x in map(json.loads,file.open()):
            g=x['g'];k=x['k'];lo=x['n_lo'];hi=x['n_hi'];b=x['b']
            assert 40<=lo<=hi<=228 and 2<=g<=39 and b==2*k-2
            assert lo==hi or lo-k>=g
            # The adjoined rectangle must not overlap any received earlier.
            mask=(2**(hi-lo+1)-1)<<(lo-40)
            assert not (seen[g,k]&mask)
            seen[g,k]|=mask
            U=[(u,C(lo-k,u)*C(k,g-u)) for u in range(g+1)]
            V=[(v,C(b,v)*C(hi-b,g-v)) for v in range(g+1)]
            U=[x for x in U if x[1]];V=[x for x in V if x[1]]
            assert U and V
            hinges,direct=grids(g)
            use=hinges if x['method']=='two_hinges' else direct
            assert x['method'] in ('two_hinges','all_gap_degrees')
            for H in use:assert_upper(H,U,V)
            meth[x['method']]+=1;boxcnt+=1
    # Reconstruct the region from the original q and dense predicates,
    # rather than from the box generator's index bounds.
    req=defaultdict(int)
    for n in range(40,229):
        for s in range(n):
            q,b=divmod(2*n-2-2*s,n)
            if q!=0 or 34*(s-1)>=31*(n-1):continue
            for g in range(2,40):req[g,n-s]|=1<<(n-40)
    assert seen==req
    return dict(accepted_boxes=boxcnt,triples=sum(bits.bit_count() for bits in req.values()),
                methods=meth,inputs_sha256=inputs,seconds=round(time.monotonic()-start,2))
if __name__=='__main__':print(json.dumps(check(),indent=2))
