"""Screen the fractional part of a rational leading square before selecting any base witness."""
from math import gcd,isqrt
from sympy import n_order
from functools import lru_cache
from collections import Counter
import argparse
import sys


@lru_cache(None)
def periodic_fragment(n,t):
    if t==1:
        return (0,1,1)
    width=int(n_order(10,t))
    mod=10**width-1
    block=n*(mod//t)
    digits=str(block).zfill(width)
    prev=digits[-1]+digits[:-1]
    diff=int(''.join(str(abs(ord(a)-ord(b))) for a,b in zip(prev,digits)))
    g=gcd(diff,mod)
    return diff//g,mod//g,width


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--tmax',type=int,default=100)
    p.add_argument('--max-width',type=int,default=500)
    args=p.parse_args()
    sys.set_int_max_str_digits(0)
    summary=Counter()
    for t in range(1,args.tmax+1,2):
        if t%5==0:continue
        width=int(n_order(10,t*t)) if t>1 else 1
        if width>args.max_width:continue
        # alpha has lowest terms K*c/t where v2,v5(K) enforce anchoring.
        # z=alpha^2/(2*10^h) has numerator 20*c^2 or 50*c^2 (h odd or even).
        for C in [20,50]:
            residues={C*c*c%(t*t) for c in range(1,t*t+1) if gcd(t,c)==1}
            n_ok=0
            for r in residues:
                vv,dd,w=periodic_fragment(r,t*t)
                summary['scanned']+=1
                # A rational square has square denominator in lowest terms.
                if isqrt(dd)**2!=dd:continue
                summary['square_den']+=1
                n_ok+=1
                if t>3 and n_ok<=3:
                    print('square denominator example',t,C,r,w,dd,flush=True)
            if n_ok:print('pass counts',t,width,C,n_ok,len(residues),flush=True)
    print(summary,flush=True)
