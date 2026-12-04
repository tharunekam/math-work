"""Classify cubic polynomial sections via the odd root sets of 1+x, 1+vx, 1+cx."""
from pathlib import Path
import json
import sympy as S

v,k,n=S.symbols('v k n')
def f(x):return S.factor(x)
def roots(expr,par):
    return {z for z in S.ground_roots(S.fraction(f(expr))[0],par)}
def ok(kval):return kval!=0 and abs(kval)<1
def qall(fv):
    fv=f(fv); num,den=S.fraction(fv)
    if S.degree(den,v)!=0:return False
    lc=f(S.Poly(num,v).LC()/den)
    if lc<=0 or not all(S.integer_nthroot(x,2)[1] for x in (lc.p,lc.q)):return False
    return all(e%2==0 for _,e in S.factor_list(num,v)[1])
def failed_square(num,par):
    pol=S.Poly(num,v);d=pol.degree()
    if d%2:return S.Integer(1),[]
    top=d//2; coeff={top:S.Integer(1)};lc=pol.LC()
    for j in range(top-1,-1,-1):
        coeff[j]=f((pol.nth(top+j)/lc - sum(a*b for e,a in coeff.items() for h,b in coeff.items() if e+h==top+j))/2)
    failed=[f(pol.nth(j)/lc-sum(a*b for e,a in coeff.items() for h,b in coeff.items() if e+h==j)) for j in range(top)]
    failed=[S.fraction(a)[0] for a in failed if a]
    return f(S.gcd_list(failed)) if failed else S.Integer(0),list(map(str,failed))
def solve():
    Z=-(k+2)/k; h=(1+k)/(1-k); P=1/k**2
    m=k**2*(1-k)/(1+k); c=1+m*v*(v-Z)
    rows=[]
    for z,p,q in ((1,1,P),(1,1,h),(0,P,h),(Z,P,h)):
        d=f((z-p-q)/2); w=f((p*q+2*(p+q)*d+d*d)/(2*d)); ss=f(w+d)
        r=f(1/(p*q*ss**2)); rr=f(-1-r*z*w*w+r*((p+q)*ss*ss+2*p*q*ss))
        row=dict(z=str(z),p=str(p),q=str(q),w=str(w),r=str(r),linear_residual=str(rr))
        exceptions=roots(S.fraction(f(d))[0],k)|roots(S.fraction(f(ss))[0],k)
        row['singular']=list(map(str,sorted(z0 for z0 in exceptions if ok(z0))))
        assert all((f(d.subs(k,z0))==0 or f(ss.subs(k,z0))==0) for z0 in exceptions if ok(z0))
        if rr:
            candidates={z0 for z0 in roots(rr,k) if ok(z0)}
        else:
            x=-1+r*(v-z)*(v-w)**2
            C=f(v-q) if z==1 else f((v-z)*(v-p)*(v-q))
            G=f((1+c*x)/C); F,D=S.fraction(G);assert S.degree(D,v)==0
            gg,failed=failed_square(F,k);row['square_residual_gcd']=str(gg)
            if not gg: raise RuntimeError(('generic section',str(z),str(q)))
            candidates=roots(gg,k)|roots(S.Poly(F,v).LC(),k)
            candidates={z0 for z0 in candidates if ok(z0)}
        row['candidates']=list(map(str,sorted(candidates)))
        row['valid']=[]
        for z0 in sorted(candidates-exceptions):
            zz,ww,rr0,cc=[f(S.sympify(t).subs(k,z0)) for t in (z,w,r,c)]
            xx=f(-1+rr0*(v-zz)*(v-ww)**2)
            if qall((1+xx)*(1+v*xx)*(1+cc*xx)):
                row['valid'].append([str(z0),str(xx)])
        rows.append(row)
    # Only A=(v-Z), B=1 is left. z=0 cannot make 1+vx a square.
    # Parameter n^2=1-Z, k=2/(n^2-2). Both choices of sign appear as n varies.
    kval=2/(n*n-2);Z0=1-n*n;w0=(Z0+2+2*n)/4
    a=f(8/(Z0*(4*w0-Z0)));r0=a*a;xx=f(-1+r0*(v-Z0)*(v-w0)**2)
    c0=f(c.subs(k,kval));g=f((1+c0*xx)/(v-Z0)); F,D=S.fraction(g);assert S.degree(D,v)==0
    gg,failed=failed_square(F,n)
    if not gg:raise RuntimeError('generic B=1')
    cand={t for t in roots(gg,n)|roots(S.Poly(F,v).LC(),n) if abs(t)>2}
    valid=[]
    for t0 in sorted(cand):
        x0=f(xx.subs(n,t0));c1=f(c0.subs(n,t0))
        if qall((1+x0)*(1+v*x0)*(1+c1*x0)):valid.append([str(f(kval.subs(n,t0))),str(x0)])
    rows.append(dict(case='B=1,z=Z',square_residual_gcd=str(gg),candidates=list(map(str,sorted(cand))),valid=valid))
    return rows
if __name__=='__main__':
    rows=solve()
    Path(__file__).with_name('all-cubic-sections.json').write_text(json.dumps(rows,indent=2)+'\n')
    for row in rows: print(row)
