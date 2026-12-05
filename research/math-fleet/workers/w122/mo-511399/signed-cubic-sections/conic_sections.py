"""Build the signed interpolants on Sadowski's five-mark conic in its rational parameter."""
from flint import fmpz_poly as P,fmpq_poly as Q
from itertools import combinations,product
from math import lcm,prod
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
X=P([0,1]);one=P([1]);zero=P()
def vec(f):return [int(x) for x in f.coeffs()] or [0]
def plcm(a,b):return a*(b//a.gcd(b))
class Rat:
    def __init__(self,n=0,d=1):
        if isinstance(n,Rat):self.n,self.d=n.n,n.d;return
        n=P(n);d=P(d);assert d;g=n.gcd(d)
        if d.leading_coefficient()<0:g=-g
        self.n=n//g;self.d=d//g
    def __add__(self,y):y=Rat(y);return Rat(self.n*y.d+self.d*y.n,self.d*y.d)
    __radd__=__add__
    def __neg__(self):return Rat(-self.n,self.d)
    def __sub__(self,y):return self+(-Rat(y))
    def __rsub__(self,y):return Rat(y)+(-self)
    def __mul__(self,y):y=Rat(y);return Rat(self.n*y.n,self.d*y.d)
    __rmul__=__mul__
    def __truediv__(self,y):y=Rat(y);return Rat(self.n*y.d,self.d*y.n)
    def __pow__(self,i):return Rat(self.n**i,self.d**i)
    def sqrt(self):return Rat(self.n.sqrt(),self.d.sqrt())
def clear(lst):
    dv=one
    for z in lst:dv=plcm(dv,z.d)
    return [z.n*(dv//z.d) for z in lst],dv
def mult(A,B):
    z=[P() for _ in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):z[i+j]+=a*b
    return z
def build(size=4):
    t=Rat(13-4*X-X**2,X**2-33);s=2+Rat(X)*(t+1)
    assert (s*s-(33*t*t+46*t+17)).n==0
    A=[Rat(1),12*t+7,12*t*t+19*t+8]
    xs=[Rat(0),t,(21*t+13-3*s)/2,4*t+1,(21*t+13+3*s)/2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
    ys=[prod((1+a*x for a in A),start=Rat(1)).sqrt() for x in xs]
    (aa,C),(ns,D),(ys,E)=clear(A),clear(xs),clear(ys)
    family=dict(coefficients=[vec(p) for p in aa],coefficient_denominator=vec(C),inputs=[vec(p) for p in ns],input_denominator=vec(D),ordinates=[vec(p) for p in ys],ordinate_denominator=vec(E))
    (root/'five-conic-family.json').write_text(json.dumps(family,separators=(',',':'))+'\n')
    cpol=[one]
    for a in aa:cpol=mult(cpol,[C,a])
    out=[]
    for inds in combinations(range(6),size):
        dx=prod((ns[j]-ns[i] for i,j in combinations(inds,2)),start=one)
        Z=[one];pcs=[]
        for i in inds:Z=mult(Z,[-ns[i],D])
        for i in inds:
            u=one;v=[one]
            for j in inds:
                if i!=j:u*=ns[i]-ns[j];v=mult(v,[-ns[j],D])
            sc=ys[i]*(dx//u);assert u*(dx//u)==dx;pcs.append([sc*p for p in v])
        for tail in product((1,-1),repeat=size-1):
            signs=(1,*tail);q=[sum((sig*b[i] for sig,b in zip(signs,pcs)),start=zero) for i in range(size)]
            rr=[C**3*v for v in mult(q,q)]
            for j,c in enumerate(cpol):rr[j]-=(E*dx)**2*c
            H=[P() for _ in range(size-1)];rem=list(rr)
            for e in reversed(range(size-1)):
                c=rem[e+size];H=[v*Z[-1] for v in H];H[e]+=c
                rem=[v*Z[-1] for v in rem]
                for i,z in enumerate(Z):rem[e+i]-=z*c
            assert not any(rem)
            gg=H[0]
            for z in H[1:]:gg=gg.gcd(z)
            assert gg
            H=[z//gg for z in H]
            raw=mult(H,Z);j=next(j for j,z in enumerate(raw) if z)
            assert all(rr[i]*raw[j]==rr[j]*raw[i] for i in range(len(rr)))
            while H and not H[-1]:H.pop()
            assert H
            common=one if len(H)<2 else H[-1]
            for v in H[1:-1]:common=common.gcd(v)
            ff=[vec(z) for z,e in common.factor()[1] if z.degree()>0 and z.gcd(X*X-33).degree()==0]
            out.append(dict(indices=inds,signs=signs,residual=[vec(z) for z in H],good_factors=ff))
        print(inds,[(len(v['residual']),len(v['good_factors'])) for v in out[-8:]],flush=True)
    path='five-conic-residuals.json' if size==4 else f'five-conic-residuals-{size}.json'
    (root/path).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':build(int(sys.argv[1]) if len(sys.argv)>1 else 4)
