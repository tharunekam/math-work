"""Square-gap bounds along u²−33v² | 32 using a polynomial square root at m²=33."""
from math import isqrt,prod
from fractions import Fraction as F
from flint import fmpz
from conic_sections import P,Q,X,vec,root
from conic_divisors import g0,coeff_bound,pell,hval,roots_at,marks
import json,sys
def div_order(p):
    assert p;e=0
    while p%g0==0:p//=g0;e+=1
    return e
def certify(H):
    C,B,A=H;n=max(p.degree() for p in H);Delta=B*B-4*A*C
    assert Delta and B
    r=div_order(B);assert div_order(Delta)==2*r and div_order(A*C)>2*r
    f=Delta//(g0**(2*r));d=n-2*r;ell=d//2+1
    q=Q((B//(g0**r))%g0);mod=Q(g0);fieldpoly=Q(f)
    common,inv,w=(2*q).xgcd(mod);assert common==1
    for i in range(1,ell):
        diff,rem=divmod(fieldpoly-q*q,mod**i);assert not rem
        q+=((diff*inv)%mod)*(mod**i)
    L=int(q.denom());p=q.numer();R,rem=divmod(L*L*f-p*p,g0**ell);assert not rem and R and p.degree()<=d+1
    Hq,K=coeff_bound(p);Ar=sum(abs(int(r))*6**i for i,r in enumerate(R.coeffs()))
    U=2*Hq*32**ell*Ar
    vmax=isqrt(14*Hq*K)+1
    c=abs(int(p[d+1]))*32**(d//2)
    if c:
        assert d%2==0
        vmax=max(vmax,isqrt(14*c*(12*c+2))+1)
        U*=2*(12*c+2)
    vmax=max(vmax,int(fmpz(U).root(2*ell-d))+1)
    specials=[]
    for g,e in R.factor()[1]:
        if g.degree()!=1:continue
        frac=F(-int(g[0]),int(g[1]));u,v=frac.numerator,frac.denominator
        delta=u*u-33*v*v
        if u>0 and delta in (-1,-2,-4,-8,-16,-32):specials.append([u,v])
    return dict(r=r,d=d,ell=ell,L=L,p=vec(p),R=vec(R),max_fractional_coefficient=c,vmax=vmax,extra_parameters=specials)
def run():
    rows=json.loads((root/'five-conic-residuals.json').read_bytes());out=[]
    for j,row in enumerate(rows):
        if row['good_factors'] or len(row['residual'])<3:continue
        H=list(map(P,row['residual']));C,B,A=H;Delta=B*B-4*A*C
        if not C:continue
        cert=certify(H);vmax=cert['vmax'];extra=cert['extra_parameters']
        maxv=max([vmax]+[v for u,v in extra]);pts=[p for p in pell(maxv) if p[1]<=vmax or [p[0],p[1]] in extra]
        hits=[]
        for u,v,delta,t,s in pts:
            for n in roots_at(H,u,v):
                if n>0 and n.denominator==1:
                    x=int(n);F0=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
                    assert isqrt(F0)**2==F0
                hits.append([u,v,t,str(n)])
        out.append(dict(id=j,certificate=cert,parameter_count=len(pts),rational_residuals=hits))
    (root/'five-conic-runge.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('COMPLETE',len(out),'max v digits',max(len(str(p['certificate']['vmax'])) for p in out),'params',sum(p['parameter_count'] for p in out),'rational',[(z['id'],z['rational_residuals']) for z in out if z['rational_residuals']],flush=True)
if __name__=='__main__':run()
