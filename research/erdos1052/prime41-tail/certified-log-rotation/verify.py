from fractions import Fraction as F
from math import prod

S = 10**30
N = 60
K = (3,5,7,13,127,163,1303,3301,3361,8191)
assert 2*(1+F(1,2**760)) < F(100006,100000)*prod(F(p+1,p) for p in K)

def ln_interval(x):
    t = (x-1)/(x+1)
    assert 0 <= t < 1
    a = 2*sum((t**(2*i+1)/ (2*i+1) for i in range(N)), F(0))
    return a, a+2*t**(2*N+1)/((2*N+1)*(1-t*t))

l2,u2 = ln_interval(F(2))
assert l2 > F(1,2)

def log2_interval(x):
    a,b = ln_interval(x)
    return a/u2,b/l2

def cell(x):
    a,b = log2_interval(x)
    lo = int(S*a)
    assert F(lo,S) < a <= b < F(lo+1,S)
    return lo

L = cell(F(41,32))
H = cell(F(5,4))
W = cell(F(100006,100000))
assert F(1,2**759) < F(1,S)
print('scale',S,'terms',N)
print('fractional log2(41), log2(5), cap floors:',L,H,W)

# A second enumeration uses direct modular multiplication rather than rotation.
for h,start,stop in [(1,1,1047649),(5,0,806816)]:
    offset = H if h==5 else 0
    r = (offset + start*L)%S
    for v in range(start,stop):
        assert W+1 < r and r+v+1 < S-1, (h,v,r)
        r = (r+L)%S
    assert 0 < r and r+stop+1 < W
    for v in range(start,stop):
        z = (offset+v*L)%S
        assert z>W+1 and z+v+1<S-1
    print('h',h,'first relaxed hit',stop,'residue floor',r,'excluded',stop-start)

for k in range(3,9):
    d = 806816*(2*k-4)+240833*max(0,k-4)
    # b > D*log2(41); a >= b+2 and a = 2 mod 4.
    a = ((d*(5*S+L))//S+3)
    a += (2-a)%4
    print('omega',k,'D>=',d,'a>=',a)
print('PASS: exact rational enclosures and two integer residue traversals')
