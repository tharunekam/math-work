"""Finite arithmetic in the computer-free equality-288 contradiction."""
from fractions import Fraction as F
from itertools import product
from math import comb

sizes=range(8,19)
r1=(0,243,486)

def K(n):
    return (n-8)*(n-13)*(n-14)

def L(n):
    return -F((n-15)*(n-13)*(n-9),35)

def U(n):
    return F((n-13)*(n*n-20*n+94),10)

def moment_sum(p,ell):
    # Newton coefficients at 0 for the cubic polynomial p.
    row=[p(x) for x in range(4)]
    coef=[]
    while row:
        coef.append(row[0])
        row=[y-x for x,y in zip(row,row[1:])]
    return sum(c*m for c,m in zip(coef,[729,7776,40176,133920-27*ell]))

for n in sizes:
    assert K(n)>=8*(n%3==0)
    assert L(n)<=(n%3==2)<=U(n)
    if n%3:
        assert (3*comb(n,3)+6*n*(n%3==1)
                == 1040*(n%3==1)+952*(n%3==2)-224*n+36*comb(n,2)+27*(n==11))
assert [n for n in sizes if K(n)==8*(n%3==0)]==[8,12,13,14]
for ell in range(8):
    assert moment_sum(K,ell)==1296-162*ell
    assert moment_sum(L,ell)==F(1701,5)+F(162*ell,35)
    assert moment_sum(U,ell)==F(2997,5)-F(81*ell,5)

at_equality={8:351,12:162,14:216}
assert sum(at_equality.values())==729 and sum(n*c for n,c in at_equality.items())==7776
assert sum(comb(n,2)*c for n,c in at_equality.items())==40176
# The first two moment equations on sizes 8,13,14 after removing b12=162 are nonsingular.
assert 5*63-6*50==15

patterns=set()
for rank in range(4):
    for signs in product([1,2],repeat=rank):
        for c in range(3):
            hist=[0]*3
            for vec in product(range(3),repeat=rank):
                hist[(sum(s*x*x for s,x in zip(signs,vec))+c)%3]+=1
            if rank==3:
                assert sorted(hist)==[6,9,12]
            patterns.add(tuple(v*3**(6-rank) for v in hist))
assert (162,0,567) not in patterns
# Every restriction to any three diagonalized nonzero variables has strictly
# positive frequencies in all three residues, ruling out equality for any larger rank.
assert {a for a in patterns if a[0]<162 and F(1701,5)<=a[2]<=F(2997,5)}=={r1}

base=(1040*243+952*486-224*7776+36*40176)//3
assert base==139968
slices=[31*81,32*81,31*81+243]
bounds=[base-2*t for t in slices]
assert min(bounds)>133920
print("N0 < 162; 341 <= N2 <= 599; sole profile",r1)
print("Three layer totals",slices,"give third-moment lower bounds",bounds)
print("Exact identity: M3 = 139968 - 2*T + 9*b11, so T >= 3024.")
