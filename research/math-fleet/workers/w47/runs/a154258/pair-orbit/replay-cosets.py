"""Independent sorted-integer replay of peeling plus first-coordinate collision audit.
Usage: python replay-cosets.py 1500 sparse-1500-193.log
"""
from fractions import Fraction
from math import gcd,lcm,isqrt
import sys,numpy as np

B=int(sys.argv[1])
path=sys.argv[2]
ps=[p for p in range(3,B+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
def period(p):
    a,b=0,1
    v=[]
    while not v or (a,b)!=(0,1):
        v.append(a)
        a,b=b,(a+b)%p
    return np.array(v,dtype=np.int64)
cycles={p:period(p) for p in ps}
rem=set(ps)
groups=refinements=cosets=injective=period_checks=0
for p,v in cycles.items():
    T=len(v)
    assert T%2==0
    if p!=5:
        split=pow(5,(p-1)//2,p)==1
        assert (p-1 if split else 2*(p+1))%T==0
        period_checks+=1
for row in open(path):
    if row.startswith('peel '):
        cost,tail=row[5:].split(':')
        cut=set(map(int,tail.split()))
        assert cut and cut<=rem
        L=lcm(6,*(len(cycles[p]) for p in rem-cut))
        terms=[]
        for p in sorted(cut):
            v=cycles[p]
            T=len(v)
            g=gcd(L,T)
            d=T//g
            assert g%2==0
            peaks=[max(np.unique(v[i::g],return_counts=True)[1]) for i in range(g)]
            assert max(peaks)<=2
            cosets+=g
            injective+=sum(m==1 for m in peaks)
            terms.append([p,g,d,min(d*d,int(max(peaks))*d)])
        total=lambda:sum((Fraction(m,d*d) for p,g,d,m in terms),Fraction(0))
        for t in terms:
            if total()<1:
                break
            p,g,d,m=t
            v=cycles[p]
            T=len(v)
            i=np.arange(T,dtype=np.int64)
            keys=(((i[:,None]%g)*g+i[None,:]%g)*p+(v[:,None]+v[None,:]**2)%p).ravel()
            keys.sort()
            cuts=np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1,len(keys)]
            t[3]=int(np.max(np.diff(cuts)))
            refinements+=1
        assert total()<1 and Fraction(cost)<1,(row,total())
        rem-=cut
        groups+=1
    elif row.startswith('core:'):
        assert rem==set(map(int,row[5:].split()))
print('primes',len(ps),'groups',groups,'core',len(rem),'exact refinements',refinements,'cosets',cosets,'injective cosets',injective,'split period checks',period_checks)
