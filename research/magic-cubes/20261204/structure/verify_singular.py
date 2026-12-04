"""Verify the full supplied CRT certificate using the alternate short Weierstrass model."""
import json,sys
from sympy import isprime
from math import gcd
from pathlib import Path
def allowed(p):
    assert isprime(p) and p>=7
    inv=lambda n:pow(n%p,-1,p)
    xo=4; yo=4
    def add(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a; xx,yy=b
        if x==xx and (y+yy)%p==0:return None
        m=(3*x*x*inv(2*y) if x==xx else (yy-y)*inv(xx-x))%p
        xm=(m*m-x-xx)%p
        return xm,(m*(x-xm)-y)%p
    def cube(z):return z%p==0 or pow(z%p,(p-1)//3,p)==1
    good=[cube(inv(3)) and cube(10*inv(3))]
    P=(xo,yo); iv4=inv(4); Q=P
    while Q is not None:
        X,Y=Q;assert (Y*Y-X**3+48)%p==0
        t=X*iv4%p
        good.append(cube((t**3+2)*inv(3)) and cube((10*t**3-7)*inv(3)))
        Q=add(Q,P)
    return good
report=json.loads(Path(sys.argv[1]).read_text());M,R=1,[0];count=0
for step in report['steps']:
    N=int(step['period']);assert N%M==0
    live=[x+k*M for k in range(N//M) for x in R]
    for p in step['primes']:
        cond=allowed(p);assert N%len(cond)==0
        live=[x for x in live if cond[x%len(cond)]];count+=1
    assert len(live)==step['residues']
    M,R=N,live
assert sorted(R)==list(map(int,report['residues']))
assert min((min(x,M-x)-1 for x in R if x not in (1,M-1)),default=M-2)==int(report['max_excluded_absolute_index_except_one'])
print(count,'prime certificates independently verified;',len(R),'final residue classes;',report['max_excluded_absolute_index_except_one'],'verified bound.')
