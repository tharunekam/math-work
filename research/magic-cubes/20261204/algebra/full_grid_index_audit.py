"""Independent audit of already specified full-grid k<=3 certificates."""
from collections import Counter
from fractions import Fraction as F
from math import comb,gcd
from functools import cache
import sympy as sy

u=sy.symbols('u')
def plus(P,Q,reduce):
    x,y=P
    a,b=Q
    slope=reduce(x*x/(y*y) if P==Q else (b-y)/(a-x))
    intercept=reduce(y-slope*x)
    third=reduce(-3*slope*slope*intercept/(slope**3-1)-x-a)
    return reduce(-(slope*third+intercept)),reduce(-third)

@cache
def point(n):
    if n==1:return 1,u
    if n<0:
        a,b=point(-n);return -b,-a
    i=n//2
    return plus(point(i),point(n-i),sy.factor)

def forms(f):
    a,b=sy.fraction(sy.cancel(f))
    A,B=sy.Poly(a,u),sy.Poly(b,u)
    degree=max(A.degree(),B.degree())
    content=gcd(int(A.content()),int(B.content()))
    return tuple(tuple(int(p.nth(i))//content for i in range(degree+1)) for p in (A,B))

def poly(c,x):
    z=0
    for e in reversed(c):z=z*x+e
    return z

def certify_chart(A,B,threshold):
    """Exact Taylor/triangle inequality on a partition, independent of Bernstein coefficients."""
    @cache
    def taylor(c,x,rad):
        d=len(c)-1
        return abs(poly(c,x))-sum(abs(sum(c[j]*comb(j,i)*x**(j-i) for j in range(i,d+1)))*rad**i for i in range(1,d+1))
    def visit(l,r,d=0):
        h=(r-l)/2;m=(r+l)/2
        if max(taylor(A,m,h),taylor(B,m,h))>threshold:return 1,d
        assert d<14
        a,b=visit(l,m,d+1);c,e=visit(m,r,d+1)
        return a+c,max(b,e)
    return visit(F(-1),F(1))

def check_polys():
    X,Y=point(3);R=forms(Y/X);assert max(sum(map(abs,f)) for f in R)==11
    for n,cap,vg in [(2,7,3),(-2,8,3),(4,2,6),(-4,1,6)]:
        A,B=forms(point(n)[0]/X)
        P=sy.Poly.from_list(A[::-1],u);Q=sy.Poly.from_list(B[::-1],u)
        resultant=abs(int(P.resultant(Q)))
        assert set(sy.factorint(resultant))|set(sy.factorint(gcd(A[-1],B[-1])) )=={3}
        counts=[]
        for e in [vg,vg+1]:
            mod=3**e
            finite=sum(poly(A,z)%mod==poly(B,z)%mod==0 for z in range(mod))
            remote=sum(poly(A[::-1],z)%mod==poly(B[::-1],z)%mod==0 for z in range(0,mod,3))
            counts.append((finite,remote))
        assert sum(counts[0]) and not sum(counts[1])
        delta=len(A)-len(R[0])
        boundary=F(11*3**vg,(cap+1)**delta)
        boxes=[certify_chart(A,B,boundary),certify_chart(A[::-1],B[::-1],boundary)]
        print('lower multiple',n,'degrees',len(A)-1,len(R[0])-1,'gcd3 exponent',vg,'residue counts',counts,'real bound strictly exceeds',boundary,'dyadic(leaves,depth)',boxes,'cap',cap)

def census():
    tally=Counter();one=[]
    for b in range(1,9):
        for a in range(-8,9):
            if gcd(a,b)!=1 or a in (0,b,-b):continue
            U=F(a,b)
            P=(F(1),U);pairs={1:P}
            for n in range(2,5):
                i=n//2;pairs[n]=plus(pairs[i],pairs[n-i],lambda x:x)
            for n in range(1,5):
                X,Y=pairs[n];pairs[-n]=(-Y,-X)
            X,Y=pairs[3]
            if X==0:continue
            r=Y/X
            if r<=1:continue
            eligible=[]
            for n in (1,-1,2,-2,4,-4):
                x,y=pairs[n];s=x/X
                if s<=1 or max(s.numerator,s.denominator)>r.numerator:continue
                assert (y/X)**3==s**3+r**3-1
                eligible.append((n,s))
            tally[len(eligible)]+=1
            if eligible:one.append((U,r,eligible))
    print('signed degree-three generator census',dict(tally),'one-neighbor records',one)
    assert tally=={0:23,1:1}

def compare_moving_maps():
    import subprocess
    from pathlib import Path
    root=Path(__file__).resolve().parent.parent
    source=(root/'global/full_multiple_intersections.gp').read_text()
    source=source[:source.index('main(5)')]
    source+='\nL=lower_maps(u,5);for(j=1,5,print(j," ",getv(L,j));print(-j," ",getv(L,-j)));\n'
    proc=subprocess.run([str(root/'elliptic/runtime/usr/bin/gp'),'-fq'],input=source,text=True,capture_output=True,check=True)
    rows=proc.stdout.strip().splitlines()
    assert len(rows)==10
    for row in rows:
        n,expr=row.split(' ',1)
        f=sy.sympify(expr.replace('^','**'),locals={'u':u})
        assert sy.cancel(point(int(n))[0]-f)==0
    print('All ten signed moving Weierstrass maps agree with the independent Fermat-plane chord maps.')

if __name__=='__main__':
    assert 144**3*46<F(7,2)**15
    z=sy.symbols('z');v=(z**4+18*z*z-27)/(8*z**3)
    r=(3*(z*z-1)/(2*z))**2/(z*z-1)-2
    y=3*(z*z-1)/(2*z)*(1-r)-z
    m=sy.factor((y-z)/(r-1));X=sy.factor(m*m/(z*z-1)-r-1)
    V=sy.factor(m*(1-X)-z)
    for f in (V,v-V):
        a,b=sy.fraction(sy.factor(f))
        for p in (a,b):
            co=sy.Poly(p.subs(z,z+3),z).all_coeffs()
            assert all(c>=0 for c in co) and any(c>0 for c in co)
    print('k=2 group law confirms D3(z)>0 and D2(z)>D3(z) for z>3')
    check_polys()
    census()
    compare_moving_maps()

