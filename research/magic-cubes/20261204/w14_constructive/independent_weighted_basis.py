"""Check four exact points and a rank certificate without PARI or group libraries."""
from fractions import Fraction
from pathlib import Path
from itertools import permutations

def plus(A,B,p):
    if A is None:return B
    if B is None:return A
    x,y=A;u,v=B
    if x==u and (y+v)%p==0:return None
    slope=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(slope*slope-x-u)%p
    return z,(slope*(x-z)-y)%p

def times(n,A,p):
    T=None
    while n:
        if n%2:T=plus(T,A,p)
        n//=2
        if n:A=plus(A,A,p)
    return T

def reduce_pt(A,p):
    x,y=A
    if x.denominator%p==0:
        assert y.denominator%p==0
        return None
    return tuple(a.numerator*pow(a.denominator,-1,p)%p for a in A)

lines=Path(__file__).with_name('weighted_rank4_model.tsv').read_text().splitlines()
d=int(lines[0]);all_pts=[tuple(map(Fraction,l.split())) for l in lines[1:]]
pts=[*all_pts[:3],all_pts[-1]]
assert all(y*y==x**3+16*d*d for x,y in pts)
rows=[]
for p,row in ((29,[1,0,0,0]),(59,[1,0,1,0]),(89,[1,1,4,2]),(239,[1,0,2,1])):
    assert d%p and (p+1)%5==0 and (p+1)%25 and p%3==2
    proj=[times((p+1)//5,reduce_pt(P,p),p) for P in pts]
    g=proj[0]
    assert g and times(5,g,p) is None and all(times(e,g,p)==v for e,v in zip(row,proj))
    rows.append(row)
det=0
for a in permutations(range(4)):
    term=(-1)**sum(a[i]>a[j] for i in range(4) for j in range(i+1,4))
    for i in range(4):term*=rows[i][a[i]]
    det+=term
assert det%5 and d%11
n=1+sum(1 for x in range(11) for y in range(11) if (y*y-x**3-16*d*d)%11==0)
assert n==12
print('Four exact curve equations, four 5-torsion projections verified; determinant modulo 5',det%5,'and E(F11) order',n)
