"""Intersect signed four-point interpolation cubics with a split elliptic family."""
from itertools import combinations,product
from pathlib import Path
from math import isqrt
import sympy as sy
import json,sys
root=Path(__file__).resolve().parent
t,x=sy.symbols('t x');K=sy.QQ.frac_field(t)
def families(name):
    if name=='sadowski':
        A=[1,t**2+2,(t**2+1)*(t**3-t**2+2*t-1)*(t**3+t**2+2*t+1)]
        X=[0,t**2+1,t*(t-1)*(t**2-t+2),t*(t+1)*(t**2+t+2),t**6+2*t**4+t**2-2]
    elif name=='andrasek':
        A=[1,t**4-3*t**2+1,t**6-7*t**4+13*t**2-3]
        X=[0,t**2-5,t**2-1,t**4-2*t**3-3*t**2+6*t-1,t**4+2*t**3-3*t**2-6*t-1]
    else:raise ValueError(name)
    return A,X
def rootpoly(z):
    c,fs=sy.factor_list(z);assert isqrt(c)**2==c and all(e%2==0 for p,e in fs)
    y=sy.prod(p**(e//2) for p,e in fs)*isqrt(c);assert sy.expand(y*y-z)==0
    return y
def vec(z):
    return [int(w) for w in reversed(sy.Poly(z,t).all_coeffs())]
def solve(name):
    A,X=families(name);Y=[rootpoly(sy.prod(1+q*n for q in A)) for n in X]
    X=list(map(sy.sympify,X));P=lambda u:sy.Poly(u,x,domain=K)
    curve=P(sy.prod(1+a*x for a in A));base=[P(x-z) for z in X]
    result=[]
    for inds in combinations(range(5),4):
        productX=sy.prod(base[i] for i in inds);pieces=[]
        for i in inds:
            others=[j for j in inds if j!=i];num=sy.prod(base[j] for j in others)
            den=sy.prod(sy.Poly(X[i]-X[j],t).as_expr() for j in others)
            pieces.append(num.mul_ground(K.from_sympy(sy.cancel(Y[i]/den))))
        for tail in product((1,-1),repeat=3):
            signs=(1,*tail);q=sum((a*b for a,b in zip(signs,pieces)),P(0));h=(q*q-curve).exquo(productX)
            assert h.degree() in (0,1,2)
            coeffs=h.clear_denoms()[1]
            # Extract common denominators in the parameter across the residual coefficients.
            hc=list(reversed(h.all_coeffs()));ff=[sy.fraction(sy.cancel(c)) for c in hc];den_all=sy.lcm([p[1] for p in ff]);hp=[sy.cancel(n*den_all/d) for n,d in ff];common=sy.gcd_list(hp);hp=[sy.cancel(v/common) for v in hp];scale=sy.ilcm(1,*[sy.Poly(v,t).clear_denoms()[0] for v in hp]);hp=[sy.expand(v*scale) for v in hp]
            badpoly=[*(X[i]-X[m] for i,m in combinations(inds,2)),den_all,common,h.LC()];bad=set()
            if h.degree()==2:
                v=K.from_sympy(h.discriminant());num,den=map(lambda z:z.as_expr(),[v.numer,v.denom])
                badpoly.extend([num,den]);c,fs=sy.factor_list(num*den);sf=sy.prod(z for z,e in fs if e%2)
                # Clear square parts of the signed rational content.
                p0,q0=map(int,sy.fraction(c));sgn=1 if p0>0 else -1
                sf*=sgn*sy.prod(p for p,e in sy.factorint(abs(p0*q0)).items() if e%2)
                disc=vec(sf);vlead=disc[-1];runge=vlead>0 and len(disc)%2==1 and isqrt(vlead)**2==vlead
            else:disc=[];runge=False
            fact=h.factor_list()[1] if len(disc)<=1 else []
            linear=[]
            for f,e in fact:
                if f.degree()==1:
                    y=sy.cancel(-f.nth(0)/f.nth(1));n,d=sy.fraction(y);linear.append([vec(n),vec(d),e])
            for p0 in badpoly:
                for pp in sy.fraction(sy.cancel(p0)):
                    if pp==0:continue
                    for fac,exp in sy.factor_list(pp)[1]:
                        fz=sy.Poly(fac,t)
                        if fz.degree()==1:
                            z=sy.cancel(-fz.nth(0)/fz.nth(1))
                            if z.is_Integer and z>=0:bad.add(int(z))
            result.append(dict(indices=inds,signs=signs,degree=h.degree(),residual=[vec(z) for z in hp],bad=sorted(bad),discriminant=disc,runge=runge,linear=linear))
        print(name,inds,[len(v['discriminant'])-1 for v in result[-8:]],flush=True)
    out=root/f'interpolation-{name}.json';out.write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':solve(sys.argv[1])
