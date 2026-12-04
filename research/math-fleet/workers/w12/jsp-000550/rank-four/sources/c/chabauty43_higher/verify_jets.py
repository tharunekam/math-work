"""Independent modular-division-polynomial verification of all rank-four Taylor data."""
import ast
import json
import sys
from functools import cache
from pathlib import Path

p=449
p2=p*p
p3=p**3
inv=lambda z,n=p3:pow(z,-1,n)
affine_roots={}
for y in range(p):
    affine_roots.setdefault(y*y%p,[]).append(y)

def hensel(x,f,derivative):
    for _ in range(2):
        x=(x-f(x)*inv(derivative(x)))%p3
    assert f(x)%p3==0
    return x

def mu(a,b,c,X,Y,n):
    """Use formal z of [n]P, from its division polynomials, modulo p^3."""
    assert Y%p and n%p
    x=(X+a*inv(3))%p3
    A=(b-a*a*inv(3))%p3
    B=(c-a*b*inv(3)+2*a**3*inv(27))%p3
    y=Y%p3
    @cache
    def psi(j):
        if j<5:
            return (0,1,2*y,3*x**4+6*A*x*x+12*B*x-A*A,
                    4*y*(x**6+5*A*x**4+20*B*x**3-5*A*A*x*x
                         -4*A*B*x-8*B*B-A**3))[j]%p3
        h=j//2
        if j%2:
            return (psi(h+2)*psi(h)**3-psi(h-1)*psi(h+1)**3)%p3
        return (psi(h)*inv(2*y)*(psi(h+2)*psi(h-1)**2
                                  -psi(h-2)*psi(h+1)**2))%p3
    s=psi(n)
    assert s%p==0
    phi=(x*s*s-psi(n-1)*psi(n+1))%p3
    denom=(psi(n+2)*psi(n-1)**2-psi(n-2)*psi(n+1)**2)%p3
    z=(-4*y*phi*s*inv(denom))%p3
    return z//p*inv(n,p2)%p2

def compute(i,root,data):
    z=hensel(root,lambda z:z**6-6*z**4-6*z**3+54*z*z-12*z+14,
             lambda z:6*z**5-24*z**3-18*z*z+108*z-12)
    values=[sum(coef*z**j for j,coef in enumerate(poly))*inv(den)%p3
            for den,poly in data]
    eta,D,a,b,c,*coords=values
    assert (321*eta+34*z**5+47*z**4-224*z**3+506*z*z+6784*z+2852)%p3==0
    q=eta*inv(27)%p3
    si=-(27*q**3+32*q*q-56*q-4)*inv(20*q*q-8*q-16)%p3
    assert (si*si+5)%p3==0
    u=32+20*si
    v=-1512-216*si
    h=486**2+(u+eta)*486*17+(v+eta*(u+eta))*17**2
    bar0=eta**3+(32-20*si)*eta**2+(-1512+216*si)*eta-2916+11664*si
    bar1=3*eta**2+2*(32-20*si)*eta-1512+216*si
    bar2=3*eta+32-20*si
    assert [D,a,b,c]==[s%p3 for s in (h*bar0,h*bar1,h*h*bar0*bar2,h**3*bar0**2)]
    f=lambda x:((x+a)*x+b)*x+c
    df=lambda x:3*x*x+2*a*x+b
    pts=list(zip(coords[::2],coords[1::2]))
    assert all((y*y-f(x))%p3==0 for x,y in pts)
    redpts=[(x,y) for x in range(p) for y in affine_roots.get(f(x)%p,[])]
    n=len(redpts)+1
    logs=tuple(mu(a,b,c,x,y,n) for x,y in pts)
    yield ('LOG',i,root,n,logs)
    yield ('JET',i,eta%p,-1,-1,eta//p,0,D%p,0)
    for x0,y0 in redpts:
        if y0:
            x=x0
            y=hensel(y0,lambda v:v*v-f(x),lambda v:2*v)
            local=mu(a,b,c,x,y,n)
        else:
            x=hensel(x0,f,df)
            y=local=0
        if x0:
            phi=(eta+D*inv(x))%p3
            r=phi%p
            slope=-2*y*D*inv(x)**2%p2
            second=(-D*df(x)*inv(x)**2+4*D*y*y*inv(x)**3)%p
        else:
            q=inv(eta*x+D)
            phi=x*q%p3
            r=p
            slope=2*y*D*q*q%p2
            second=(D*df(x)*q*q-4*eta*D*y*y*q**3)%p
        yield ('JET',i,r,x0,y0,phi//p,slope,second,local)

base=Path(__file__).resolve().parent
data=json.loads((base/'algebra43.json').read_text())
assert len(data)==13
roots=[i for i in range(p) if (i**6-6*i**4-6*i**3+54*i*i-12*i+14)%p==0]
assert len(roots)==6
rows={row for i,r in enumerate(roots,1) for row in compute(i,r,data)}
expected=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith('JET '):expected.add(('JET',*ast.literal_eval(line[4:])))
    if line.startswith('LOG '):
        i,r,n,L=ast.literal_eval(line[4:])
        expected.add(('LOG',i,r,n,tuple(L)))
assert rows==expected,(len(rows),len(expected),list(rows-expected)[:2])
print("Using integer arithmetic, verified",len(rows)-6,"Taylor rows and 24 logarithms.")
