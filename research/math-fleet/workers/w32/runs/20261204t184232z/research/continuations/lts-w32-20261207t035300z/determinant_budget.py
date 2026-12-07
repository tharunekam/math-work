"""Independent exact norm-fiber determinant-product audit, including prime powers."""
from collections import defaultdict,Counter
from itertools import product,combinations
from math import gcd,isqrt,prod,comb
import json

def factors(n):
    ans=[];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:e+=1;n//=p
            if p%4==1:ans.append((p,e))
        p+=1 if p==2 else 2
    if n>1 and n%4==1:ans.append((n,1))
    return ans
def root_power(p,e):
    r=next(a for a in range(1,p) if a*a%p==p-1)
    q=p
    for j in range(1,e):
        r+=q*(-((r*r+1)//q)*pow(2*r,-1,p)%p);q*=p
    assert (r*r+1)%q==0
    return r,q
def direction(x,y):
    g=gcd(x,y);x,y=x//g,y//g
    return (-x,-y) if y<0 or (y==0 and x<0) else (x,y)
def audit(A,B,M,selected=None):
    a,b,c,d=M
    assert a*d-b*c!=0
    def sq(x,y):return (a*x+b*y)**2+(c*x+d*y)**2
    D=Counter((x-u,y-v) for u,v in A for x,y in B)
    hist=Counter();fib=defaultdict(dict)
    for (x,y),mult in D.items():
        N=sq(x,y);assert N>0
        hist[N]+=mult;fib[N][direction(x,y)]=(x,y)
    assert gcd(*hist)==1
    counters=Counter(cross_pairs=sum(hist.values()),norms=len(hist))
    for N,ff in fib.items():
        V=list(ff.values());m=len(V);counters['max_dirs']=max(counters['max_dirs'],m)
        if selected is None:F=factors(N)
        else:
            F=[]
            for block in selected:
                p=next(p for p in block if N%p==0);e=0;v=N
                while v%p==0:e+=1;v//=p
                F.append((p,e))
        if m<3 or not F:continue
        counters['nontrivial_fibers']+=1
        dets=[abs(x*v-y*u) for (x,y),(u,v) in combinations(V,2)]
        assert all(dets);C=max(dets);Pdet=prod(dets);Q=comb(m//2,2)+comb((m+1)//2,2)
        de=1
        for p,e in F:
            r,q=root_power(p,e);j=(e+1)//2;pe=p**j
            labels=[]
            for x,y in V:
                U=a*x+b*y;W=c*x+d*y
                assert (U+r*W)*(U-r*W)%q==0
                if (U+r*W)%pe==0:labels.append(0)
                else:assert (U-r*W)%pe==0;labels.append(1)
            for i,k in combinations(range(m),2):
                if labels[i]==labels[k]:
                    x,y=V[i];u,v=V[k];assert (x*v-y*u)%pe==0
                    counters['same_orientation_pair_tests']+=1
            assert labels.count(0)*(labels.count(0)-1)//2+labels.count(1)*(labels.count(1)-1)//2>=Q
            counters['prime_power_slots']+=1;counters['exponent_ge_two']+=e>=2
            counters['small_prime_slots']+=p<=max(abs(x) for v in V for x in v)
            de*=pe
        assert Pdet%de**Q==0 and de**Q<=C**comb(m,2)
        assert de<=C**3
        counters['determinant_product_tests']+=1
        counters['max_selected_primes']=max(counters['max_selected_primes'],len(F))
    return dict(counters)
if __name__=='__main__':
    results=[]
    for s in range(4,25,2):
        A=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==0]
        B=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==1]
        for M in [(1,0,0,1),(1,1,0,1),(2,1,1,1),(1,2,-1,1)]:
            results.append(dict(s=s,M=M,**audit(A,B,M)))
    # Read committed BigInt coordinate output instead of the separate local
    # Python reconstruction files. This is a portability-only input change.
    for r in json.load(open('direction_pair_lift_results.json')):
        s=r['s'];shape=r['shape']
        if shape=='mirror':
            A=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==0]
            B=[(x,y) for x,y in product(range(s),repeat=2) if (x+y)%2==1]
        else:
            A=[(x,y) for x,y in product(range(s),repeat=2) if shape=='slab' or x+y<s]
            B=[(x,y+s) for x,y in A]
        z,w=map(lambda x:tuple(map(int,x)),(r['z'],r['w']))
        M=(z[0],w[0],z[1],w[1])
        results.append(dict(s=s,shape=shape,mode=r['mode'],**audit(A,B,M,r['blocks_primes'])))
    sums=Counter()
    for r in results:
        for k,v in r.items():
            if isinstance(v,int) and k!='s':
                if k.startswith('max_'):sums[k]=max(sums[k],v)
                else:sums[k]+=v
    print(json.dumps(dict(scopes=len(results),totals=dict(sums),results=results),indent=2))
