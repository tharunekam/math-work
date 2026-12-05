"""Peel groups of primes by exact bounds on a one- or two-coordinate cycle."""
import ctypes
import json
import sys
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from peel import primes, factor

lib=ctypes.CDLL(sys.argv[3]); P=ctypes.POINTER(ctypes.c_int)
lib.peak.argtypes=[P,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int]
def cycles(bound):
    ans={}
    for p in primes(bound)[1:]:
        a,b=0,1;v=[]
        while not v or (a,b)!=(0,1):
            v.append(a);a,b=b,(a+b)%p
        ans[p]=v
    return ans

def run(bound):
    vs=cycles(bound);rem=set(vs);groups=[]
    periods={p:len(v) for p,v in vs.items()}
    buf={p:(ctypes.c_int*len(v))(*v) for p,v in vs.items()}
    opts={}
    for p,T in periods.items():
        for q,e in factor(T).items():
            for j in range(1,e+1):
                if 6%(q**j):opts.setdefault(q**j,set()).add(p)
    @lru_cache(None)
    def scalar(p,g):
        v=vs[p];return max(max(Counter(v[i::g]).values()) for i in range(g))
    @lru_cache(None)
    def fine(p,g,upper):
        value=lib.peak(buf[p],periods[p],p,g,upper)
        if value<0:raise MemoryError
        return value
    while True:
        options=sorted(((max(x),-len(x),sorted(x)) for vals in opts.values()
                        if (x:=vals&rem)),reverse=True)
        found=False
        for _,__,lst in options:
            cut=set(lst);L=lcm(6,*(periods[p] for p in rem-cut))
            terms=[]
            for p in lst:
                T=periods[p];g=gcd(T,L);d=T//g
                upper=scalar(p,g)*d
                terms.append([p,g,d,upper])
            cost=sum((Fraction(m,d*d) for p,g,d,m in terms),Fraction())
            if cost>=1:
                for term in sorted(terms,key=lambda z:z[2]**2,reverse=True):
                    p,g,d,upper=term
                    if d<=1 or (periods[p]>16000):continue
                    m=fine(p,g,upper)
                    cost-=Fraction(upper-m,d*d);term[3]=m
                    if cost<1:break
            if cost>=1:continue
            groups.append(dict(terms=terms,cost=str(cost)))
            rem-=cut;found=True;break
        if not found:break
    return dict(bound=bound,primes=len(vs),groups=groups,core=sorted(rem))

if __name__=='__main__':
    root=Path(sys.argv[2]);root.mkdir(parents=True,exist_ok=True)
    data=run(int(sys.argv[1]))
    (root/'refined.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    (root/'refined-core.txt').write_text(' '.join(map(str,data['core']))+'\n')
    print('bound',data['bound'],'groups',len(data['groups']),'core',len(data['core']),flush=True)
