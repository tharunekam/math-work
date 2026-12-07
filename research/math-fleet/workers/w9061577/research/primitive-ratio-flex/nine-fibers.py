"""Exact rational bounds used by the two-sided real period strip and the nine families."""
from fractions import Fraction as F
from math import isqrt

N=210768
K=27*N*N-4
lo,hi=F(1731,2000),F(13,15)
assert lo*lo<F(3,4)<hi*hi
assert hi/lo<F(164,163) and 3-F(1,163)<4*lo*lo<4*hi*hi<3+F(1,163)

def arctan_bounds(x, terms):
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(terms))
    r=x**(2*terms+1)/(2*terms+1)
    return min(s,s+(-1)**terms*r),max(s,s+(-1)**terms*r)

a,b=arctan_bounds(F(1,5),9)
c,d=arctan_bounds(F(1,239),4)
pi_lo,pi_hi=16*a-4*d,16*b-4*c
assert F(333,106)<pi_lo<pi_hi<F(355,113)
def exp_bounds(t,n):
    term=F(1); s=term
    for k in range(1,n+1):
        term*=t/k
        s+=term
    nxt=term*t/(n+1)
    return s,s+nxt/(1-t/(n+2))

xlo,xhi=F(4346,10**6),F(4350,10**6)
assert exp_bounds(2*lo*pi_lo,24)[0]>1/xhi
assert exp_bounds(2*lo*pi_hi,24)[1]<1/xlo
assert exp_bounds(2*hi*pi_lo,24)[0]>F(6250,27)
def quad(x): return 1-240*x+2160*x*x
def tail(x): return 12960*x**3/(1-3*x)
assert 4320*xhi<240
assert quad(xlo)+tail(xhi)<-F(1,1000)
xhi_upper=F(27,6250)
assert quad(xhi_upper)-tail(xhi_upper)>F(1,1000)
assert 24*xhi/(1-xhi)<F(1,2) and 2*xhi<F(1,100)
assert 55296*10**8<8*K
assert 27*(2*(257**3-257)-N)**2-4>6912*10**9
assert (K*K-4*(32+216*N*N))>4*110592*10**9
assert K%97==0 and K%(97**2)!=0

def divs(x):
    out=[]
    for d in range(1,isqrt(x)+1):
        if x%d==0:
            out.extend((d,-d))
            if d*d!=x: out.extend((x//d,-x//d))
    return sorted(out)
def square(n): return n>=0 and isqrt(n)**2==n
midpoints=[]
for s in divs(N):
    y=4*(N//s)-s*s+4
    if y%3==0 and square(y//3) and (isqrt(y//3)-s)%2==0:
        midpoints.append(s)
progressions=[]
for j in divs(N//3):
    y=N//(3*j)-j*j+1
    if y%2==0 and square(y//2): progressions.append(j)
assert not midpoints and not progressions
print("two-sided strip: rational nonzero |j| < 10^-8; distinct isogenous values force cyclic degree 3")
print("fixed-difference invariants < 10^-8; fixed-sum and ratio invariants in the negative 10^-9 interval")
print(f"opposite midpoint invariant collision: {len(divs(N))} signed divisors, {len(midpoints)} solutions")
print(f"repeated absolute differences: {len(divs(N//3))} signed divisors, {len(progressions)} arithmetic progressions")
