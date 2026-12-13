# Independent complete registered-pair audit of exact_zero.cpp output.
# Prime residuals: exact division by all independently sieved primes <= sqrt(p).
import csv, math
from collections import Counter
from pathlib import Path
import numpy as np
ns=[int(x) for x in Path('zero-prefix-targets.txt').read_text().split()]
H_by_n={}
for r in csv.DictReader(open('shards.csv')):
    lo,hi,H=(int(r[k]) for k in ('lo','hi','H'))
    for n in ns:
        if lo<=n<=hi: H_by_n[n]=H
assert len(ns)==len(set(ns))==len(H_by_n)
R=math.isqrt(max(ns));a=np.ones(R+1,dtype=np.bool_);a[:2]=False
for p in range(2,math.isqrt(R)+1):
    if a[p]:a[p*p::p]=False
ps=np.flatnonzero(a).astype(np.int64)
assert int(ps[-1])<=R
lines=iter(open('exact-zero.txt'));total_pairs=total_primes=trial=0
with open('exact-zero-summary.csv','w') as out:
    w=csv.writer(out,lineterminator='\n');w.writerow(['target','H','eligible_indexed_pairs','indexed_representations','distinct_prime_summands','prime_residuals'])
    for n in ns:
        f=[0,1];c=[math.comb(0,0)]
        while f[-1]<=n:f.append(sum(f[-2:]))
        t=1
        while c[-1]<=n:c.append(math.comb(2*t,t)//(t+1));t+=1
        cnt=Counter();pairs=0
        for s,F in enumerate(f[2:],2):
            for t,C in enumerate(c[1:],1):
                p=n-F-C
                if p<3:continue
                v,ss,tt,q,d=map(int,next(lines).split());assert (v,ss,tt,q)==(n,s,t,p) and s<=n+1 and t<=n
                if d:assert 1<d<p and p%d==0
                else:
                    z=ps[:np.searchsorted(ps,math.isqrt(p),side='right')];assert np.all(p%z!=0);trial+=len(z)
                    if p&1:cnt[p]+=1;assert F+C>H_by_n[n]
                pairs+=1
        assert len(cnt)>=4
        w.writerow([n,H_by_n[n],pairs,sum(cnt.values()),len(cnt),' '.join(map(str,sorted(cnt)))])
        total_pairs+=pairs;total_primes+=sum(cnt.values())
    assert next(lines,None) is None
print('verified',len(ns),'indexed pairs',total_pairs,'indexed prime witnesses',total_primes,'independent trial divisions',trial)
