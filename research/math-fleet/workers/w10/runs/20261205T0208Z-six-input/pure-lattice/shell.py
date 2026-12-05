"""All signed pure P0,P_(4t+1) vectors at L1=3..6 and four 2-torsion translates."""
import gzip,hashlib,json
from functools import cache
from math import gcd,isqrt,lcm
from pathlib import Path
from fractions import Fraction
from sympy.polys.fields import field
from sympy.polys.domains import QQ
F,t=field('t',QQ)
b=12*t+7;c=12*t*t+19*t+8;L=b*c
# u=L*(x+1); 0, C-b and C-c are the three branches.
roots=(F.zero,L-c,L-b)
A=-sum(roots);B=roots[1]*roots[2]
p,q=L,L*(4*t+2)
yp,yq=L,L*4*(2*t+1)*(3*t+1)*(4*t+3)
def dbl(z):return (z*z-B)**2/(4*z*(z*z+A*z+B))
def xadd(x,z,minus):return ((x*z-B)/(x-z))**2/minus
@cache
def at(m,n):
    if m<0 or (m==0 and n<0):return at(-m,-n)
    if not n:
        if m==1:return p
        if m%2==0:return dbl(at(m//2,0))
        return xadd(at(m-1,0),p,at(m-2,0))
    if not m:
        if n==1:return q
        if n%2==0:return dbl(at(0,n//2))
        return xadd(at(0,n-1),q,at(0,n-2))
    if m%2==0 and n%2==0:return dbl(at(m//2,n//2))
    if m>1:return xadd(at(m-1,n),p,at(m-2,n))
    s=1 if n>0 else -1
    if abs(n)==1:return ((s*yq-yp)/(q-p))**2-A-p-q
    return xadd(at(1,n-s),q,at(1,n-2*s))
def translate(u,j):
    if j:
        e=roots[j-1];r,h=[v for v in roots if v!=e]
        u=e+(e-r)*(e-h)/(u-e)
    return u/L-1
def coeff(P):
    return [Fraction(P.get((i,),0).numerator,P.get((i,),0).denominator) for i in range(P.degree(),-1,-1)] if P else [Fraction(0)]
def primitive(fr):
    f,g=coeff(fr.numer),coeff(fr.denom)
    den=lcm(*(q.denominator for q in f+g))
    f,g=[int(q*den) for q in f],[int(q*den) for q in g]
    com=gcd(*f,*g)*(1 if g[0]>0 else -1)
    return tuple(x//com for x in f),tuple(x//com for x in g)
def cutoff(fr):
    d=coeff(fr.denom);c0=abs(d[0])
    quo,rem=fr.numer.div(fr.denom)
    if not rem:return None
    rr=coeff(rem); H=lcm(*(v.denominator for v in coeff(quo)))
    # For t>bound: leading term dominates all others of d and r, 0<|r/d|<1/H.
    D0=2*sum(abs(v) for v in d[1:])/c0
    R0=sum(abs(v) for v in rr[1:])/abs(rr[0])
    gap=2*H*sum(abs(v) for v in rr)/c0
    return max(1,int(D0),int(R0),int(gap))
def pell(N):
    out={}
    for v in range(1,23):
        w=isqrt(33*v*v-32)
        if w*w!=33*v*v-32:continue
        while w<=33*N+23:
            if w>23 and (w-23)%33==0: out[(w-23)//33]=v
            w,v=23*w+132*v,4*w+23*v
    return sorted(out.items())
def horner(p,n):
    h=0
    for a in p:h=h*n+a
    return h
def known(n,s):
    x=[n,4*n+1,(21*n+13+3*s)//2,(21*n+13-3*s)//2,(16*n*n+20*n+5)*(144*n**3+276*n*n+157*n+24)]
    assert len(set(x))==5 and (21*n+13+3*s)%2==0
    return x
def search():
    coords={}; labels=[]
    for m in range(7):
        for n in range(-6,7):
            if m==0 and n<0:continue
            if not 3<=m+abs(n)<=6:continue
            u=at(m,n)
            for j in range(4):
                f=translate(u,j); pp,dd=primitive(f)
                key=(pp,dd)
                lab=[m,n,j]
                if key in coords:coords[key]['representatives'].append(lab);continue
                bound=cutoff(f);out=[];poles=[];checks=0;positive=[]
                if bound is not None:
                    for nt,ss in pell(bound):
                        checks+=1;v=horner(dd,nt)
                        if not v:poles.append(nt);continue
                        h,rem=divmod(horner(pp,nt),v)
                        if rem:continue
                        if h>0:
                            P=(1+h)*(1+(12*nt+7)*h)*(1+(12*nt*nt+19*nt+8)*h);Y=isqrt(P)
                            assert Y*Y==P
                            positive.append(dict(t=nt,x=h,y=Y,in_source=h in known(nt,ss)))
                        out.append([nt,h])
                coords[key]=dict(numerator=pp,denominator=dd,representatives=[lab],bound=bound,
                    parameter_checks=checks,integral=out,positive=positive,poles=poles)
            print('point',m,n,flush=True)
    p=Path(__file__).resolve().parent
    results=list(coords.values())
    bts=(json.dumps(results,separators=(',',':'))+'\n').encode()
    (p/'functions.json.gz').write_bytes(gzip.compress(bts,mtime=0))
    summary=dict(signed_representatives=sum(len(x['representatives']) for x in results),
                 distinct_functions=len(results),polynomial=[x for x in results if x['bound']==None],
                 all_poles=[(x['representatives'],x['poles']) for x in results if x['poles']],
                 maximum_bound=max(x['bound'] or 0 for x in results),specializations=sum(x['parameter_checks'] for x in results),
                 integral=[(x['representatives'],x['integral']) for x in results if x['integral']],
                 positive=[(x['representatives'],x['positive']) for x in results if x['positive']],
                 functions_sha256=hashlib.sha256(bts).hexdigest())
    (p/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':search()
