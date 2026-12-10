from fractions import Fraction
from math import ceil

# Exact numerical inputs used in the general peeling estimate.
assert 1619**2 > 1619*1000+1000**2
assert 1619**10 < 2**7*1000**10
# 2^(t/4)>=t for integer t>=16: base, and monotone ratio 2^(1/4)>17/16.
assert 2**16 == 16**4
assert 2*16**4 > 17**4
# Minimal C satisfying the integer threshold, and sample dyadic budgets.
for d in range(1,10000,2):
    C=max(2,(14*d+20+34)//35)
    assert 35*C>=14*d+20
    if C>2: assert 35*(C-1)<14*d+20
    for k in [max(C,16),max(C,16)+C, max(C,16)+3*C]:
        a=k//C-1
        assert C*(1+a)<=k
assert max(2,(14*15+20+34)//35)==7
# A sharper fixed-D=30 square threshold, using exact rational arithmetic.
L=271
for j,A in [(1,Fraction(33,50)),(2,Fraction(17,50))]:
    a,b=A.numerator,A.denominator
    q=L**j;v=q-q//L;B=4*q*(a*v//(3*b))
    assert B>1
    left=B**a*1000**(15*b)*v**(2*b)
    right=1619**(15*b)*(v+1)**(2*b)
    assert left>right
    print('square threshold',j,A,'v',v,'B',B,'strict comparison',left>right)
assert Fraction(33,50)+Fraction(17,50)==1
print('dyadic rule checked on 5000 odd cores; finite regression only; symbolic proof in README')
# Small square groups: use earlier exact first-level factor counts, retain
# composite candidate integers at level two (only weakens the capacity).
def luc(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a
for l,h1,H in [(7,6,37),(11,7,80),(13,10,107)]:
    q=l*l;Q,r=divmod(luc(15*q),luc(15*l));assert r==0
    P=1;h=0;k=0
    while P<=Q:
        k+=1;p=2*q*k+1
        if p%5 in (1,4): P*=p;h+=1
    assert h-1==H
    total=Fraction(h1,l-1)+Fraction(H,q-l)
    assert total<2
    print('small square',l,H,total)
