"""Complete equal-kernel matches with x small, y arbitrarily high within a specified ceiling."""
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
from enumerate import A,factors,divisors

def scan(X,Y):
    bound=isqrt(Y+1)
    probes=0;raw=0;candidate_count=0
    @lru_cache(maxsize=8192)
    def convergents(D):
        nonlocal probes,raw
        a0=isqrt(D)
        assert a0*a0<D
        m=0;den=1;a=a0;n2,n1=0,1;q2,q1=1,0;found={}
        while True:
            n=a*n1+n2;q=a*q1+q2
            if q>bound:break
            probes+=1
            norm=n*n-D*q*q
            if norm and D%abs(norm)==0:
                found.setdefault(norm,[]).append((n,q))
            m=den*a-m;den=(D-m*m)//den;a=(a0+m)//den
            n2,n1=n1,n;q2,q1=q1,q
        raw+=1
        return found
    hits=[];rows=[]
    for x in range(1,X+1):
        ps=set()
        for v in [x,x+1,8*x+1]:
            ps^={p for p,e in factors(v).items() if e%2}
        d=prod(ps);seen=set();states=0
        for h in divisors({p:1 for p in ps}):
            ks={p:1 for p in ps|{7} if h%p}
            for k in divisors(ks):
                if h==k:continue
                states+=1;D=h*k
                sign=k if k<h else -h
                for p,q in convergents(D).get(sign,[]):
                    if p%abs(sign):continue
                    if k<h:a,b=q,p//k
                    else:a,b=p//h,q
                    y=h*a*a
                    assert k*b*b==y+1
                    if x<y<=Y and y not in seen:
                        seen.add(y)
                        z=d*y*A(y)
                        if isqrt(z)**2==z:hits.append([x,y,d])
        candidate_count+=len(seen)
        rows.append([x,states,len(seen)])
    return dict(X=X,Y=str(Y),total_distribution_tests=sum(r[1] for r in rows),candidate_y_tests=candidate_count,
                actual_cf_streams=raw,convergents=probes,hits=hits)
if __name__=='__main__':
    X=int(sys.argv[1]);Y=int(sys.argv[2]);res=scan(X,Y)
    Path(sys.argv[3]).write_text(json.dumps(res,indent=2)+'\n');print(res)
