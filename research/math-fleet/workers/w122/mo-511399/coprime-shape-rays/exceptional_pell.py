"""Construct positive square marks on the discriminant-coincidence shape rays."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import gzip,hashlib,json,sys

@lru_cache(maxsize=None)
def unit(D):
    a0=isqrt(D)
    if a0*a0==D:return None
    m,d,a=0,1,a0
    x0,x1,y0,y1=1,a,0,1
    while x1*x1-D*y1*y1!=1:
        m=d*a-m;d=(D-m*m)//d;a=(a0+m)//d
        x0,x1=x1,a*x1+x0;y0,y1=y1,a*y1+y0
    return x1,y1

def candidates(B,D,k,pmax,steps,maxdigits):
    P=B*D
    seeds=set()
    for p in range(-pmax,pmax+1):
        w2=k*k+4*(B*p+k)*(D*p-k)
        if w2<0:continue
        w=isqrt(w2)
        if w*w==w2:
            u=2*P*p+(D-B)*k
            for first in [-u,u]:
                for second in [-w,w]:seeds.add((first,second))
    if not seeds:return
    ray_unit=unit(P)
    for u,w in sorted(seeds):
        for _ in range(steps+1):
            if abs(u)>10**maxdigits:break
            assert u*u-P*w*w==(B*B+B*D+D*D)*k*k
            p,rem=divmod(u-(D-B)*k,2*P)
            q,qrem=divmod(B*p+k,D)
            if rem==0 and qrem==0 and 0<p<q and gcd(p,q)==1 and D*p-k>0:
                L=D*p-k;g=gcd(L,B*p*q);x,xrem=divmod(4*g*D,k*k)
                if not xrem:
                    abc=(p*L//g,q*L//g,B*p*q//g)
                    val=prod(1+a*x for a in abc);y=isqrt(val)
                    assert all(a>0 for a in abc) and y*y==val and 0<x
                    yield abc,x
            if not ray_unit:break
            c,s=ray_unit;u,w=c*u+P*s*w,s*u+c*w

def main():
    bmax,kmax,pmax,steps,maxdigits=map(int,sys.argv[1:6]);out,receipt=sys.argv[6:]
    results={}; rays=set()
    for B in range(1,bmax+1):
        for D in range(1,B+1):
            if gcd(B,D)!=1:continue
            for k in range(-kmax,kmax+1):
                if not k:continue
                for abc,x in candidates(B,D,k,pmax,steps,maxdigits):
                    results.setdefault(abc,set()).add(x);rays.add((B,D,k))
    digest=hashlib.sha256();hist=Counter()
    with gzip.GzipFile(out,'wb',mtime=0) as stream:
        for abc,xs in sorted(results.items()):
            hist[len(xs)]+=1
            row=(json.dumps([abc,sorted(xs)],separators=(',',':'))+'\n').encode()
            stream.write(row);digest.update(row)
    Path(receipt).write_text(json.dumps(dict(B_max=bmax,abs_k_max=kmax,abs_seed_p_max=pmax,
        unit_steps=steps,abs_U_cap_power_ten=maxdigits,positive_rays=len(rays),models=len(results),
        fixed_marks_per_model=hist,largest_coefficient_decimal_digits=max(len(str(abc[2])) for abc in results),
        uncompressed_sha256=digest.hexdigest()),indent=2)+'\n')
if __name__=='__main__':main()
