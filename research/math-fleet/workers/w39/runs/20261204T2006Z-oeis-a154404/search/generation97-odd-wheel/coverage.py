# Independently audit all lift sequences, winner inventory, indexed weights and counts.
import math, hashlib, json
from collections import Counter
lo,hi=1808757749704855,1999999999999999;M=7420738134810
f=[0,1]
while f[-1]<=hi:f.append(f[-1]+f[-2])
c=[math.comb(2*t,t)//(t+1) for t in range(1,40)]
h=Counter(a+b for a in f[2:] for b in c if a+b<=lo-3)
assert sum(h.values())==2116 and len(h)==2107 and max(h)+4094==lo
assert all(a+b<=lo-3 or a+b>hi-3 for a in f[2:] for b in c)
classes=[tuple(map(int,l.split())) for l in open('primary116.tsv')]
assert len(classes)==len({r for r,k in classes})==17844
assert classes==sorted(classes)
summary={}
for name,filter_class,stream in [('first',lambda k:k<=112,'census-primary112.tsv'),('tail',lambda k:112<k<=116,'census-primary-tail116-full.tsv')]:
    hist=Counter();distinct=tests=0;minima=[];mn=10000;targets=0;cls=0
    with open(stream) as s:
        for r,k in classes:
            if not filter_class(k):continue
            cls+=1
            assert r%2==1 and 0<=r<M
            early={x for x in h if all((r-x)%p!=0 for p in (2,3,5,7,11,13,17,19,23,29,31,37))}
            assert len(early)==k
            for n in range(lo+(r-lo)%M,hi+1,M):
                fields=s.readline().rstrip('\n').split('\t');assert len(fields)==5
                nn,score,d,w=map(int,fields[:4]);wins=list(map(int,fields[4].split(','))) if fields[4] else []
                assert nn==n and wins==sorted(set(wins)) and len(wins)==d and d<=score<=k
                assert all(x in early and n-x>4093 for x in wins) and sum(h[x] for x in wins)==w
                hist[w]+=1;targets+=1;distinct+=d;tests+=score
                if w<mn:mn=w;minima=[]
                if w==mn:minima.append([str(n),str(r),k,score])
        assert not s.read(1)
    summary[name]={'classes':cls,'targets':targets,'indexed':sum(k*v for k,v in hist.items()),'distinct':distinct,'tests':tests,'min':mn,'minima':minima,'histogram':dict(sorted(hist.items()))}
print(json.dumps(summary,sort_keys=True,separators=(',',':')))
