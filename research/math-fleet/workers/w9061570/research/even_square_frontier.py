"""Finite powerful terminal-square search for q in specified length intervals."""
import argparse
import bisect
import json
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
from powerful_width import is_prime, place
from terminal_singleton_bound import primes

def main():
    ap=argparse.ArgumentParser();ap.add_argument('minimum',type=int);ap.add_argument('maximum',type=int);ap.add_argument('out')
    ar=ap.parse_args();flo,ceil=ar.minimum,ar.maximum
    small=[2,3,7,11,13,17,19,23,29,31];G=Q(10**27,402245102011858274169);B=3*G/40
    R=lambda p:Q(10*place(p),p*p)
    windows=[(max(flo,10**(k-1)),min(ceil,10**k-1),10**k)for k in range(len(str(flo)),len(str(ceil))+1)]
    windows=[t for t in windows if t[0]<=t[1]]
    minK=min(Q(q*q,10*D)for q,h,D in windows)
    prefix=[];remain=[prod(max(Q(1),R(p))for p in small[i:])for i in range(len(small)+1)]
    def lp(i,n,c):
        if (c+1)*remain[i]<=n*minK:return
        if i==len(small):
            if n%2==0:prefix.append((Q(c+1,n),n,c))
            return
        p=small[i];lp(i+1,n,c)
        for e in range(2,100):
            N=n*p**e;C=c*place(p)*place(e)+p*place(e)+e
            if e>=10 and (C+1)*remain[i+1]<=N*minK:break
            lp(i+1,N,C)
    lp(0,1,0);prefix.sort();gains=[z[0]for z in prefix]
    budget=B/minK
    # The input bound fixes q's decimal width. All other large r have penalty
    # r²/(10D(r)) >= r/100. Higher exponents are handled with their true widths.
    limit=min(ceil,int(100*budget))
    options=sorted((1/R(p),p)for p in primes(limit)if p>=37 and 1/R(p)<budget)
    print('prefixes',len(prefix),'large primes',len(options),'budget',float(budget),flush=True)
    chosen=[];counts=[0,0,0,0,0];hits=[]
    def tail(i,cost):
        counts[0]+=1
        parts=sorted(chosen);M=1;T=0;F=1
        for p,e in parts:
            M*=place(p)*place(e);T=T*place(p)*place(e)+p*place(e)+e;F*=p**e
        upper=parts[-1][0]if parts else 31
        for lo,hi,D in windows:
            low=max(lo,upper+1);k=Q(low*low,10*D)
            start=bisect.bisect_right(gains,cost*k)
            for _,n,c in prefix[start:]:
                counts[1]+=1
                n0=n*F;c0=c*M+T
                val=25+n0*(c0*D*10+2)
                if val%64 not in {0,1,4,9,16,17,25,33,36,41,49,57}:continue
                counts[2]+=1
                root=isqrt(val)
                if root*root!=val:continue
                counts[3]+=1
                if (root+5)%n0:continue
                q=(root+5)//n0
                if not low<=q<=hi:continue
                assert n0*q*q==c0*10*D+10*q+2
                counts[4]+=1
                if is_prime(q):hits.append([n0,c0,q])
        for j in range(i,len(options)):
            v,p=options[j];tmp=cost*v
            if tmp>=budget:break
            for e in range(2,100):
                t=tmp*Q(p**(e-2)*10,place(e))
                if t<budget:
                    chosen.append((p,e));tail(j+1,t);chosen.pop()
                elif e>=10:break
    tail(0,Q(1))
    out=dict(terminal_min=flo,terminal_max=ceil,prefix_configurations=len(prefix),eligible_large_primes=len(options),
        suffix_configurations=counts[0],discriminants=counts[1],mod_64_survivors=counts[2],
        square_discriminants=counts[3],integer_terminal_solutions=counts[4],fixed_points=hits)
    Path(ar.out).write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':main()
