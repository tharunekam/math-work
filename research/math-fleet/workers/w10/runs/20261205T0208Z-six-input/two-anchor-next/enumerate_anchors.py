"""Exact two-anchor coefficient census using the frozen original continued fraction enumerator."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import gzip,json,sys,time
from sympy import factorint
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'vendor'))
from inverse import kernel,solutions

PAIRS=[(1,8),(1,5),(3,19),(5,24)]

@lru_cache(maxsize=32768)
def primes(n):
    return tuple(int(p) for p in factorint(n))


def local_ok(A,B,E):
    for L,R,e in ((A,B,-E),(B,A,E)):
        for p in primes(L):
            if p>2 and e%p and pow(e*R%p,(p-1)//2,p)!=1:return False
    return True


def coefficient_set(a,b,r,s,kr,ks,lo,hi):
    A=s*kr;B=r*ks;E=s-r;g=gcd(A,B)
    if E%g:return 'gcd',[]
    A//=g;B//=g;E//=g
    if not local_ok(A,B,E):return 'local',[]
    vmax=isqrt((s*hi+1)//ks)
    out=set()
    for U,v in solutions(A*B,A*E,vmax):
        u,j=divmod(U,A)
        if j:continue
        c,j=divmod(kr*u*u-1,r)
        if j or not lo<=c<=hi:continue
        assert 1+c*s==ks*v*v
        for x in (r,s):
            N=(1+a*x)*(1+b*x)*(1+c*x)
            assert isqrt(N)**2==N
        out.add(c)
    return 'pell',sorted(out)


def run(a,b,start,last,lo,hi,out):
    ks={r:kernel((1+a*r)*(1+b*r)) for r in range(start,last+1)}
    allc=defaultdict(set);count=Counter();begin=time.monotonic()
    with gzip.open(out/'anchor-pairs.jsonl.gz','wt',compresslevel=5) as fp:
        for r,s in combinations(ks,2):
            status,cs=coefficient_set(a,b,r,s,ks[r],ks[s],lo,hi)
            count[status]+=1
            print(json.dumps([r,s,status,cs],separators=(',',':')),file=fp)
            for c in cs:allc[c].update((r,s))
    records=sorted((c,sorted(xs)) for c,xs in allc.items())
    with gzip.open(out/'coefficients.jsonl.gz','wt',compresslevel=5) as fp:
        for c,xs in records:
            pts=[]
            for x in xs:
                v=prod(1+t*x for t in (a,b,c));y=isqrt(v);assert y*y==v
                pts.append([x,y])
            print(json.dumps([c,pts],separators=(',',':')),file=fp)
    return records,dict(pair=[a,b],anchors=[start,last],closed_coeff_bounds=[lo,hi],anchor_pair_checks=sum(count.values()),
                        cases=count,distinct_coefficients=len(records),elapsed_seconds=round(time.monotonic()-begin,3))

if __name__=='__main__':
    a,b,start,last,lo,hi=map(int,sys.argv[1:7]);out=Path(sys.argv[7]);out.mkdir(parents=True,exist_ok=True)
    print(json.dumps(run(a,b,start,last,lo,hi,out)[1]))
