"""Exact finite cutoff search for Erickson's three boundary lines."""
from math import gcd, prod
from collections import Counter
from pathlib import Path
import json

SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
def numerics(c,m,p,d):
    if d>c-1 or (c-1-d)%p: return None
    b=(c-1-d)//p
    L=b//3
    if L%2==0: L-=1
    if L<=0: return None
    e=b-3*L
    if d>L or b+d+1>=m or p*(L+e)+d+1>=m: return None
    if any((m-1-d)%i==0 for i in range(2,p+1)): return None
    return p,b,L,e,d
def find(c,m,p):
    return next((r for d in range((c-1)%p,(c-1)//(3*p+1)+1,p) if (r:=numerics(c,m,p,d))),None)
def main():
    prior=[]
    stats={}
    failures=[]
    for p in SMALL_PRIMES:
        k=1+len(prior)
        N=(k+1)*2**k
        cutoff=4*p*p*(N+1)
        step=prod(prior)
        count=Counter()
        for gap in range(step,cutoff,step):
            if gap%p==0:continue
            for u in range(3):
                m=gap+u;c=2*gap+u
                if c<=10 or m<3:continue
                w=find(c,m,p)
                if not w:
                    failures.append([p,gap,c,m])
                    count['requires_other_witness']+=1
                else:count['marked_triangle_witness']+=1
        stats[p]={'cutoff':cutoff,'gap_multiple':step,'counts':count}
        prior.append(p)
    dest=Path(__file__).with_name('finite-arithmetic-search.json')
    dest.write_text(json.dumps({'stats':stats,'failures':failures},indent=1)+'\n')
    print(stats)
    print('initial exceptions',len(failures),'max c,m',max((r[2],r[3]) for r in failures),'first',failures[:18])
if __name__=='__main__':main()
