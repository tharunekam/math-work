"""Recheck the all-Pell cubic interpolation proof with bivariate identities and different norm orbits."""
from flint import fmpz_mpoly_ctx,fmpz_poly as P,fmpz
from fractions import Fraction as Fr
from itertools import combinations,product
from math import prod,gcd,lcm,isqrt
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def read(s):return json.loads((root/s).read_bytes())
ctx=fmpz_mpoly_ctx.get(('m','x'));m,x=ctx.gens();T=P([0,1]);G=T*T-33
def multivar(p):return ctx.from_dict({(i,0):int(c) for i,c in enumerate(p.coeffs()) if c})
def hom(p,u,v,n):return sum(int(p[i])*u**i*v**(n-i) for i in range(p.degree()+1))
def rts(H,u,v):
    n=max(z.degree() for z in H);co=[hom(z,u,v,n) for z in H]
    while co and co[-1]==0:co.pop()
    if len(co)<=1:return []
    if len(co)==2:return [Fr(-co[0],co[1])]
    c,b,a=co;d=b*b-4*a*c
    if d<0 or isqrt(d)**2!=d:return []
    return sorted({Fr(-b+sg*isqrt(d),2*a) for sg in (-1,1)})
def power_bound(p):
    rem=p%G;h=abs(int(rem[0]))+6*abs(int(rem[1]));assert h>0
    return h,sum(i*abs(int(p[i]))*6**(i-1) for i in range(1,p.degree()+1))
def pell_two_steps(bound):
    out=set()
    for delta in (-32,-16,-8,-4,-2,-1):
        # Dividing by 1057+184sqrt(33) preserves positivity and decreases v above 2000.
        assert (33*2000**2-32)*1057**2>(33*184*2000)**2 and 1057**2-33*184**2==1
        for v0 in range(1,2001):
            n=33*v0*v0+delta;u0=isqrt(n);v=v0;u=u0
            if u0*u0!=n or gcd(u0,v0)!=1:continue
            while v<=bound:
                den=u*u-33*v*v;num=13*v*v-4*u*v-u*u
                if num%den==0:
                    t=num//den
                    if t>0 and (u*(t+1))%v==0:
                        s=2+u*(t+1)//v;assert s*s==33*t*t+46*t+17 and t>=4
                        out.add((u,v,delta,t,s))
                u,v=1057*u+6072*v,184*u+1057*v
    return sorted(out,key=lambda t:t[1])
def assert_chart(f):
    A=list(map(P,f['coefficients']));C=P(f['coefficient_denominator']);ns=list(map(P,f['inputs']));D=P(f['input_denominator']);Y=list(map(P,f['ordinates']));E=P(f['ordinate_denominator'])
    tnum=13-4*T-T*T;td=G;snum=2*td+T*(tnum+td);assert snum**2==33*tnum**2+46*tnum*td+17*td**2
    assert A[0]==C and A[1]*td==(12*tnum+7*td)*C and A[2]*td**2==(12*tnum**2+19*tnum*td+8*td**2)*C
    assert ns[0]==0 and ns[1]*td==tnum*D and ns[3]*td==(4*tnum+td)*D
    for i,sg in ((2,-1),(4,1)):assert 2*ns[i]*td==(21*tnum+13*td+sg*3*snum)*D
    assert ns[5]*td**5==D*(16*tnum**2+20*tnum*td+5*td**2)*(144*tnum**3+276*tnum**2*td+157*tnum*td**2+24*td**3)
    for u,v in zip(ns,Y):assert v**2*(C*D)**3==E**2*prod((C*D+a*u for a in A),start=P([1]))
    for p in (C,D,E):assert all(g.gcd(G).degree()>0 for g,k in p.factor()[1])
    return tuple([multivar(p) for p in a] for a in (A,ns,Y)),tuple(multivar(p) for p in (C,D,E))
def run():
    rows=read('five-conic-residuals.json');ds={r['id']:r for r in read('five-conic-divisors.json')};runs={r['id']:r for r in read('five-conic-runge.json')}
    (A,X,Y),(C,D,E)=assert_chart(read('five-conic-family.json'))
    surface=prod((C+a*x for a in A),start=ctx.constant(1))
    lim=max([v['vmax'] for v in ds.values()]+[r['certificate']['vmax'] for r in runs.values()]+[v for r in runs.values() for _,v in r['certificate']['extra_parameters']])
    pts=pell_two_steps(lim);identities=0;single=[]
    combos=[(inds,(1,*ss)) for inds in combinations(range(6),4) for ss in product((1,-1),repeat=3)]
    for j,r in enumerate(rows):
        inds,signs=combos[j];assert r['indices']==list(inds) and r['signs']==list(signs)
        H=list(map(P,r['residual']));V=sum((multivar(c)*(x**i) for i,c in enumerate(H)),start=ctx.constant(0));z=prod((D*x-X[i] for i in inds),start=ctx.constant(1))
        delta=prod((X[b]-X[a] for a,b in combinations(inds,2)),start=ctx.constant(1));numer=ctx.constant(0)
        for i,sig in zip(inds,signs):
            basis=prod((D*x-X[k] for k in inds if k!=i),start=ctx.constant(1))
            den=prod((X[i]-X[k] for k in inds if k!=i),start=ctx.constant(1))
            numer+=sig*Y[i]*basis*(delta//den)
        h=C**3*numer**2-(E*delta)**2*surface;rhs=V*z
        # Compare coefficient vectors over Z[m] using their nonzero leading coefficients in x.
        h0=h.to_dict();h1=rhs.to_dict();deg=max(v[1] for v in h0);assert deg==max(v[1] for v in h1)
        def lc(values):return ctx.from_dict({(i,0):c for (i,e),c in values.items() if e==deg})
        assert h*lc(h1)==rhs*lc(h0)
        g=H[0]
        for c in H[1:]:g=g.gcd(c)
        assert g.degree()==0;identities+=1
        if j in ds:
            v=ds[j];g=P(v['g']);Hg,K=power_bound(g);N=v['N'];B=v['vmax'];height=max(p.degree() for p in H)
            assert H[2]%g==0 and H[1]%g==0 and B*B>14*Hg*K and B**g.degree()>2*Hg*N
            c=H[0]
            rev=lambda p,n:P([p[n-i] for i in range(n+1)])
            for (gg,cc),bz in zip(((g,c),(rev(g,g.degree()),rev(c,height))),v['bezout']):
                nn,u,w=bz;assert N%nn==0 and P(u)*gg+P(w)*cc==nn
            small=[p for p in pts if p[1]<=B];assert len(small)==v['examined']
            occ=[p for p in small if N%hom(g,p[0],p[1],g.degree())==0]
            assert list(map(list,occ))==v['divisor_candidates']
            for u,v0,_,t,s in occ:assert not any(q>0 and q.denominator==1 for q in rts(H,u,v0))
        elif j in runs:
            v=runs[j];z=v['certificate'];nn=max(p.degree() for p in H);d=z['d'];ell=z['ell'];q=P(z['p']);R=P(z['R']);lr=z['L'];r=z['r'];B=z['vmax']
            assert d==nn-2*r and ell==d//2+1 and q.degree()<=d+1
            assert lr**2*(H[1]**2-4*H[0]*H[2])==G**(2*r)*(q*q+G**ell*R)
            Hq,K=power_bound(q);constant=abs(int(q[d+1]))*32**(d//2)
            upper=2*Hq*32**ell*sum(abs(int(c))*6**i for i,c in enumerate(R.coeffs()))
            assert B*B>14*Hq*K and R
            if constant:
                assert d%2==0 and B*B>14*constant*(12*constant+2);upper*=2*(12*constant+2)
            assert B**(2*ell-d)>upper
            special=set()
            for pol,_ in R.factor()[1]:
                if pol.degree()==1:
                    m=Fr(-int(pol[0]),int(pol[1]));u,v0=m.numerator,m.denominator
                    if u>0 and u*u-33*v0*v0 in (-1,-2,-4,-8,-16,-32):special.add((u,v0))
            assert special==set(map(tuple,z['extra_parameters']))
            pp=[p for p in pts if p[1]<=B or p[:2] in special];assert len(pp)==v['parameter_count'] and all(not rts(H,p[0],p[1]) for p in pp)
        else:
            if len(H)==1:assert H[0].degree()==0;continue
            assert H[0]==0 and H[2]
            assert all(h.gcd(G).degree()>0 for h,e in H[2].factor()[1])
            ix=next(i for i in range(6) if multivar(H[2])*X[i]+multivar(H[1])*D==0);single.append([j,ix])
    assert len(rows)==len(combos)==identities and len(ds)==103 and len(runs)==10 and len(single)==5
    res=dict(identities=identities,homogeneous_divisor_cases=len(ds),pell_square_gap_cases=len(runs),factor_cases=single,constant_cases=2,new_positive_abscissas=[])
    (root/'five-conic-complete.json').write_text(json.dumps(res,separators=(',',':'))+'\n');print(res,flush=True)
if __name__=='__main__':run()
