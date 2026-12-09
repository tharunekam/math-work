from math import gcd, lcm
from collections import Counter
from sympy import factorint
import json

def profile(b,ds):
    Q=1<<b; M=Q*Q-1
    L=lcm(Q-1,*((1<<a)-1 for a in ds)); T=L//(Q-1); S=(Q+1)//T
    assert T>1 and T*S==Q+1
    primes=[int(p) for p in factorint(S) if T%p]
    divs=[(1,1)]
    for p in primes:divs += [(d*p,-mu) for d,mu in divs]
    def F(v):
        U=(S-1)>>v; ans=0
        for g,mu in divs:
            r=(-pow((1<<(v+1))*T,-1,g))%g if g>1 else 0
            ans+=mu*((U-r)//g-(-r)//g)
        return ans
    all_counts=Counter({1:1}); units=Counter({1:1})
    for v in range(S.bit_length()):
        w=b+1-v; u=F(v)-F(v+1); a=((S-1)>>v)-((S-1)>>(v+1))
        if a:all_counts[w]=a
        if u:units[w]=u
        assert 0<=u<=a
    assert sum(all_counts.values())==S
    total=S
    for p in primes:total=total//p*(p-1)
    assert sum(units.values())==total
    return T,S,all_counts,units,primes

def main():
    out={}; replay=0
    for A in [3,5,7,9]:
        for h in range(1,11):
            b=A*h;T,S,c,u,p=profile(b,[2*h]); Q=1<<b;M=Q*Q-1;L=(Q-1)*T
            if S<2_000_000:
                z=Counter(); w=Counter()
                for s in range(1,S+1):
                    d=L*s-1; wt=(M-d).bit_count(); z[wt]+=1
                    if gcd(d,M)==1:w[wt]+=1
                assert z==c and w==u;replay+=S
    for b,ds in [(48,[32]),(60,[40]),(60,[40,24])]:
        T,S,c,u,p=profile(b,ds)
        out[str(2*b)+':'+','.join(map(str,ds))]={'T':T,'S':S,'sieved_primes':p,'total_units':sum(u.values()),'arithmetic':dict(sorted(c.items())),'units':dict(sorted(u.items()))}
        print(2*b,ds,'T',T,'S',S,'units',sum(u.values()),'primes',p,'first',list(sorted(u.items()))[:8])
    print('exact replay',replay)
    with open('unit-chart.json','w') as f:json.dump({'brute_checked':replay,'results':out},f,indent=2)
if __name__=='__main__':main()
