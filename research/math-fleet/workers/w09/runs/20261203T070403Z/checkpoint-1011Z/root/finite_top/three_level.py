"""Exact three-level terminal H2 certificates, avoiding high-dimensional flow.

A = (a,b,c,...,c), and a=y0, b=y0+y1, c=y0+y1+y2.
The elementary subset sums have only four summands for each size.
"""
from collections import Counter
from math import comb,lcm
from pathlib import Path
import json,hashlib,time

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def certificate(n):
    r=2*n-2
    denom=lcm(*(C(n,(2*(n-1-s))%n) for s in range(n)))
    monomials=Counter()
    for s in range(n):
        q,t=divmod(2*(n-1-s),n)
        scale=(1+(s==0))*(denom//C(n,t))
        for i in (0,1):
            for j in (0,1):
                su=C(n-2,s-i-j)
                if not su:continue
                for k in (0,1):
                    for ell in (0,1):
                        ru=C(n-2,t-k-ell)
                        if not ru:continue
                        ex=(q+2*i+k,q+2*j+ell,q*(n-2)+2*(s-i-j)+t-k-ell)
                        assert min(ex)>=0 and sum(ex)==r
                        monomials[ex]+=scale*su*ru
    assert sum(monomials.values())==2**n*denom
    coeffs=[]
    nscale=n**r
    lscale=2**n*denom
    for e2 in range(r+1):
        for e1 in range(r-e2+1):
            e0=r-e1-e2
            left=lscale*C(r,e2)*C(r-e2,e1)*n**e0*(n-1)**e1*(n-2)**e2
            right=nscale*sum(w*C(c,e2)*C(b+c-e2,e1) for (a,b,c),w in monomials.items())
            value=left-right
            assert value>=0,(n,(e0,e1,e2),value)
            coeffs.append(value)
    return dict(n=n,degree=r,normalization=denom,monomial_count=len(monomials),
                coefficient_count=len(coeffs),minimum=min(coeffs),zeros=sum(x==0 for x in coeffs),
                coefficient_sha256=hashlib.sha256(json.dumps(coeffs,separators=(',',':')).encode()).hexdigest()),monomials

if __name__=='__main__':
    t=time.monotonic();rows=[]
    for n in range(4,40):
        result,_=certificate(n);rows.append(result)
        print(json.dumps(result),flush=True)
    receipt=dict(status='passed',dimensions=[4,39],coefficient_count=sum(x['coefficient_count'] for x in rows),
                 seconds=round(time.monotonic()-t,3),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),rows=rows)
    Path(__file__).with_name('three-level-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
