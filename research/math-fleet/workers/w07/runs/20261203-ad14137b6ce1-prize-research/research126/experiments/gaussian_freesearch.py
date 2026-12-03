"""Fixed-cardinality local search optimizing the actual unrestricted prime set."""
from gaussian_codes import cube,support
from gaussian_cube import Z
from math import exp
from random import Random
import json
def run(d):
    tr,edge=cube(Z[:d]);N=len(tr)
    primes=sorted(support(edge,range(N))); ids={p:i for i,p in enumerate(primes)}
    E=[[tuple(ids[p] for p in v) for v in row] for row in edge]
    def lab(i,j):return E[max(i,j)][min(i,j)]
    rand=Random(487265+d)
    for n in (4,6,8,12,16,24,32):
        if n>N//2:continue
        best=10**9; stored=[]
        for trial in range(5):
            if trial==0: ar=sorted(range(N), key=lambda i:abs(tr[i]))[:n]
            else:ar=rand.sample(range(N),n)
            s=set(ar); cnt=[0]*len(primes)
            for h,i in enumerate(ar):
                for j in ar[:h]:
                    for p in lab(i,j):cnt[p]+=1
            cur=sum(w>0 for w in cnt)
            for t in range(6500):
                i=rand.randrange(n);a=ar[i];b=rand.randrange(N)
                if b in s:continue
                dif=0
                for j in ar:
                    if a==j:continue
                    for p in lab(a,j):
                        cnt[p]-=1; dif-=cnt[p]==0
                    for p in lab(b,j):
                        dif+=cnt[p]==0;cnt[p]+=1
                temp=.30*exp(-3*t/6500)
                if dif<=0 or rand.random()<exp(-dif/temp):
                    ar[i]=b; s.remove(a);s.add(b);cur+=dif
                    if cur<best:
                        best=cur;stored=sorted(ar)
                else:
                    for j in ar:
                        if a==j:continue
                        for p in lab(a,j):cnt[p]+=1
                        for p in lab(b,j):cnt[p]-=1
            assert cur==len(support(edge,ar))
        S=support(edge,stored)
        assert len(S)==best
        print(json.dumps(dict(d=d,n=n,k=best,indices=stored,actualA=sorted(abs(tr[i]) for i in stored),primeSupport=sorted(S))),flush=True)
if __name__=='__main__':
    for d in (7,8,9):run(d)
