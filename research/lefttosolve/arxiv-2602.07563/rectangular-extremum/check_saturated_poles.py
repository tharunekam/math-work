"""Compare spectral pole limits in the original recurrence with the
all-rank path formulas. No floating point and no limiting approximation."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import hashlib,json
from check_first_two_poles import numerator,ev
import sympy as sp
here=Path(__file__).resolve().parent
def symbolic():
    s,k,a=sp.symbols('s k a');m=k+a;T=k-s;r=1+(a+1)/(m*(k-2))
    D=lambda t:s+t-r*m*t/(m-s)
    g=s*D(T)/((s-1)*D(T-1));h=(m-s+1+T)/(s-1)+T*s/((s-1)*D(T-1));f=T*(T-1)/s
    assert sp.cancel(h+g*f-f.subs(s,s-1)-(m-s+1)/(s-1))==0
def derive(k,m):
    a=m-k;q=k-2;u1=1+F(a,m*(k-1));u2=1+F(a+1,m*(k-2))
    first=F(k-1,m*a)**(k-1)*prod(m-s for s in range(2,k+1))
    W=F(1);prefix=F(1);correction=F(0);unsigned=F(0)
    for s in range(2,k+1):
        t=k-s;D=lambda x:s+x-u2*m*x/(m-s)
        A=F(s*(s-1),m)*F(s-1,s)**t/D(t)
        G=F(s,s-1)*D(t)/D(t-1)
        H=F(m-s+1+t,s-1)+F(t*s,s-1)/D(t-1)
        assert A>0 and G>0
        W*=A;correction+=prefix*F(m-s+1,s-1);unsigned+=prefix*H;prefix*=G
    assert unsigned-q*(q+1)==correction>0
    return u1,u2,first,W*(q+1)**(q-1)*correction
def run():
    symbolic();rows=[]
    for k in range(3,19):
        for m in sorted(set(range(k+2,2*k+2))|{3*k,10*k,k*k+1}):
            a=m-k;pro= numerator(k,m,k);u1,u2,A,B=derive(k,m)
            poles=[1+F(s*(a+b),m*(k-s-b)) for s in range(1,k) for b in range(k-s)]
            assert sorted(poles)[:2]==[u1,u2] and poles.count(u2)==1
            C=lambda u:ev(pro,u)/pro[0]/prod(1-u/t for t in poles if u!=t)
            assert C(u1)==A>0 and C(u2)==B>0 and ev(pro,u1)>0>ev(pro,u2)
            def digest(x):
                return hashlib.sha256(str(x).encode()).hexdigest()
            rows.append({'k':k,'m':m,'u1':str(u1),'u2':str(u2),
                      'first_exact_fraction_sha256':digest(A),'second_exact_fraction_sha256':digest(B)})
        print(k,len(rows),'two-pole identities from original numerator',flush=True)
    (here/'SATURATED_POLES_CHECK.json').write_text(json.dumps({'symbolic_prefixed_telescope':True,
            'board_count':len(rows),'comparisons':2*len(rows),'boards':rows},indent=2)+'\n')
if __name__=='__main__':run()
