"""Necessary local splitting tests for the two rational cubics. No integer ranges scanned."""
import json
from math import gcd
from pathlib import Path
from functools import cache

FAMILIES = [(1,8,1,1)]+[(1,b,L,e) for b,L in [(2,2),(4,2),(2,4)] for e in (-1,1)]

@cache
def roots(q):
    return [set(x*(s-x)%q for x in range(q)) for s in range(q)]

def count(family, prime, q):
    a,b,L,e=family
    R=a*b
    common=gcd(R*L,8)
    # 4*C is used below; increasing the residue period also handles u=Lmn/2.
    period = 4*q if prime==2 and L==1 else q
    square_roots=roots(q)
    count=0; witness=None
    for m in range(period):
        for n in range(period):
            if m%prime==0 and n%prime==0:continue
            if L*m*n%2:
                # At an odd prime use 2^{-1} below; the parity condition is separate.
                if prime==2:continue
                u=(L*m*n*pow(2,-1,q))%q
            else:u=L*m*n//2
            h,j=e*L*m*m,e*L*n*n
            den=(R*L//common)*(n+e*m)**2
            val=e*(8//common)*(a*u+1)*(b*u+1)
            g=gcd(den,q)
            if val%g:continue
            red=q//g
            diff=0 if red==1 else (val//g)*pow(den//g,-1,red)%red
            for t in range((u-diff)%red,q,red):
                for H2 in (h,j):
                    s=t+H2-u
                    num=H2*H2-4*H2*t-(8*H2//R)*(a+b)-4*u*s
                    if prime==2:
                        if num%4:break
                        C=num//4%q
                    else:C=num*pow(4,-1,q)%q
                    if C not in square_roots[s%q]:break
                else:
                    count+=1
                    if witness is None:witness=[m,n,t]
    return count,witness

if __name__=='__main__':
    result={}
    for fam in FAMILIES:
        rows={}
        for p,q in [(2,4),(2,8),(2,16),(2,32),(3,3),(3,9),(5,25),(7,7),(11,11),(13,13),(17,17),(19,19)]:
            n,w=count(fam,p,q)
            rows[str(q)]=dict(local_classes=n,example=w)
        result[str(fam)]=rows
        print(fam,{q:r['local_classes'] for q,r in rows.items()})
    Path(__file__).with_name('local-filters.json').write_text(json.dumps(result,indent=2)+'\n')
