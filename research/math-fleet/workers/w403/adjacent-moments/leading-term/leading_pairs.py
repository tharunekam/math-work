"""Find all least weights and product-exponent differences allowed by exact leading bounds."""
from functools import lru_cache
from fractions import Fraction as F
from math import factorial,prod
import sys,json
from pathlib import Path
root=Path(__file__).resolve().parent
@lru_cache(maxsize=None)
def extrema(d,n):
    vals=[F(1)]
    for j in range(1,n+1):
        vals.append(vals[-1]*F(2**(n-j+1)-1,(2**(n-j))*((1<<j)-1)*(d+n-j)))
    return vals
def value(coeff,M):
    z=F(0)
    for c in reversed(coeff):z=z/M+c
    return z
@lru_cache(maxsize=None)
def high(d,n,M):return value(extrema(d,n),M)
@lru_cache(maxsize=None)
def coarse(d,n,M):
    # Consecutive reciprocals give Gaussian-binomial coefficients. The remaining
    # terms are bounded geometrically by the next term times M/(M-1).
    term=F(1);out=F(1);depth=min(4,n)
    for j in range(1,depth+1):
        term*=F(2**(n-j+1)-1,(2**(n-j))*((1<<j)-1)*(d+n-j)*M)
        out+=term
    return out if depth==n else out+term/(M-1)
def run(nmax):
    records=[];tested=resolved=0
    for s in range(1,nmax+1,2):
        if s%3==1:continue
        for t in range(3,nmax+1,2):
            if s==t+2:continue
            tested+=1;a=factorial(s);b=factorial(t+2)//2
            Q=F(b,a);N=max(Q,1/Q);assert N.denominator==1 and N.numerator.bit_count()>1
            e=N.numerator.bit_length()-1
            cand=[e,e+1] if Q>=1 else [-e-1,-e]
            found=[]
            # For a given exponent difference let c = 2^dif/Q.
            # The reciprocal ratios lie inside [1-1/M,1/(1-1/M)].
            # Hence M is bounded separately for each nearest power.
            for dif in cand:
                c=F(2)**dif/Q
                maxM=(max(c,F(1))/abs(c-1));assert maxM<=N+1
                M=2
                while M<maxM:
                    lowS=1+F(1,s*M);lowT=1+F(1,(t+2)*M)
                    if lowT/coarse(1,s,M)<c<coarse(3,t,M)/lowS:
                        highS=high(1,s,M);highT=high(3,t,M)
                        if lowT/highS<c<highT/lowS:found.append([M,dif])
                    M*=2
            if found:records.append([s,t,found])
            else:resolved+=1
    out=dict(max_cardinality=nmax,eligible_pairs=tested,excluded=resolved,surviving=records);(root/f'leading-pairs-{nmax}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(nmax,tested,resolved,'remaining',len(records),records[:10],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
