"""Bound integral residual points on primitive Pell parameters with two homogeneous Bézout identities."""
from conic_sections import P,Q,X,vec,root
from math import gcd,lcm,isqrt,prod
from flint import fmpz
from fractions import Fraction as F
import json,sys
g0=X*X-33
def rev(p,n):return P([p[n-i] for i in range(n+1)])
def identity(g,c):
    v,u,w=Q(g).xgcd(Q(c));assert v==1
    N=lcm(int(u.denom()),int(w.denom()));U=(u*N).numer();V=(w*N).numer();assert U*g+V*c==N
    return [N,vec(U),vec(V)]
def hval(p,u,v,n=None):
    n=p.degree() if n is None else n;return sum(int(p[i])*u**i*v**(n-i) for i in range(n+1))
def coeff_bound(p):
    a=p%g0;H=abs(int(a[0]))+6*abs(int(a[1]));assert H>0
    K=sum(i*abs(int(p[i]))*6**(i-1) for i in range(1,p.degree()+1));return H,K
def bound_factor(g,N):
    H,K=coeff_bound(g);return max(isqrt(14*H*K)+1,int(fmpz(2*H*N).root(g.degree()))+1)
def pell(bound):
    pts=set()
    for delta in (-1,-2,-4,-8,-16,-32):
        for i in range(1,51):
            n=33*i*i+delta
            if n<=0:continue
            j=isqrt(n)
            if j*j!=n:continue
            u,v=j,i
            while v<=bound:
                if gcd(u,v)==1:
                    T,rr=divmod(-4*v*(u+5*v),delta)
                    if not rr and T>1:
                        t=T-1;s,rr=divmod(2*v+u*T,v)
                        if not rr:
                            assert s>0 and s*s==33*t*t+46*t+17
                            pts.add((u,v,delta,t,s))
                u,v=23*u+132*v,4*u+23*v
    return sorted(pts,key=lambda p:p[1])
def roots_at(H,u,v):
    n=max(p.degree() for p in H);cs=[hval(p,u,v,n) for p in H]
    while cs and not cs[-1]:cs.pop()
    assert cs
    if len(cs)==1:return []
    if len(cs)==2:return [F(-cs[0],cs[1])]
    c,b,a=cs;d=b*b-4*a*c
    if d<0 or isqrt(d)**2!=d:return []
    return sorted({F(-b+sg*isqrt(d),2*a) for sg in (-1,1)})
def marks(t,s):
    return {0,t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}
def run():
    rows=json.loads((root/'five-conic-residuals.json').read_bytes());out=[]
    for j,r in enumerate(rows):
        if not r['good_factors']:continue
        H=list(map(P,r['residual']));c,b,a=H;n=max(p.degree() for p in H);options=[]
        for z in r['good_factors']:
            g=P(z);assert b%g==0 and a%g==0
            I=identity(g,c);J=identity(rev(g,g.degree()),rev(c,n));N=lcm(I[0],J[0]);vmax=bound_factor(g,N)
            options.append([vmax,N,z,I,J])
        vmax,N,z,I,J=min(options);g=P(z);ix=[];found=[]
        ps=pell(vmax)
        for u,v,d,t,s in ps:
            w=hval(g,u,v);assert w
            if N%w:continue
            ix.append([u,v,d,t,s])
            for n0 in roots_at(H,u,v):
                if n0.denominator==1 and n0>0:
                    x=int(n0);c0=12*t*t+19*t+8;qq=(1+x)*(1+(12*t+7)*x)*(1+c0*x)
                    assert isqrt(qq)**2==qq;found.append([t,x,x in marks(t,s)])
        out.append(dict(id=j,g=z,bezout=[I,J],N=N,vmax=vmax,examined=len(ps),divisor_candidates=ix,positive_inputs=found))
    (root/'five-conic-divisors.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('COMPLETE',len(out),'peak bound digits',max(len(str(r['vmax'])) for r in out),'total candidates',sum(len(r['divisor_candidates']) for r in out),'roots',[(r['id'],r['positive_inputs']) for r in out if r['positive_inputs']],flush=True)
if __name__=='__main__':run()
