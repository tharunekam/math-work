"""All finite concentric-ring candidates with exact dyadic rational enclosures.

Standard-library integer arithmetic and proved alternating-series remainder signs
supply every bound, including pi and cosine. No floating point is used.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm
import json

E=1<<180
ONE=(E,E);ZERO=(0,0)
def down(a,b):return a//b
def up(a,b):return -((-a)//b)
def interval(q):return (down(q.numerator*E,q.denominator),up(q.numerator*E,q.denominator))
def pos(n):return (n*E,n*E)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def times(a,b):
    if a[0]>=0 and b[0]>=0:return (down(a[0]*b[0],E),up(a[1]*b[1],E))
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return (down(min(v),E),up(max(v),E))
def scale(a,n):return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)
def divint(a,n):return (down(a[0],n),up(a[1],n))
def inv(a):
    assert a[0]*a[1]>0
    return (down(E*E,a[1]),up(E*E,a[0]))
def div(a,b):return times(a,inv(b))
def sqrt(a):
    assert a[0]>=0
    l=isqrt(a[0]*E);h=isqrt(a[1]*E)
    return (l,h+(h*h!=a[1]*E))
def atan_inv(n):
    # Partial sum through j=80 lies above true value; the next lies below.
    s=sum((F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(81)),F(0))
    return s-F(1,163*n**163),s
def pi_interval():
    a,b=atan_inv(5);c,d=atan_inv(239)
    return (interval(16*a-4*d)[0],interval(16*b-4*c)[1])
PI=pi_interval()
@lru_cache(None)
def cosine(j,n):
    assert 0<=j<=n
    if j==0:return ONE
    if j==n:return pos(-1)
    if 2*j==n:return ZERO
    g=gcd(j,n)
    if g>1:return cosine(j//g,n//g)
    z=divint(scale(PI,j),n);t=times(z,z)
    # With z <= pi < 4 the absolute terms decrease from k=2 onward.
    # Thus consecutive cutoffs 40 and 41 enclose the convergent series.
    term=ONE;partial=ONE
    for k in range(1,42):
        term=divint(times(term,t),(2*k-1)*(2*k))
        if k==41:return (minus(partial,term)[0],partial[1])
        partial=minus(partial,term) if k%2 else plus(partial,term)
    raise AssertionError
@lru_cache(None)
def chords(n):return tuple(minus(pos(2),scale(cosine(2*i,n),2)) for i in range(1,n//2+1))
def gen(m,n,shift,L):
    a,b=chords(m),chords(n)
    for i,u in enumerate(a,1):
        for j,v in enumerate(b,1):
            if i*n<j*m:yield 'AB',sqrt(div(u,v))
    if m%2 and n%2:
        t=cosine(shift,L);ts=times(t,t)
        for i,u in enumerate(a,1):
            v=sqrt(minus(plus(u,ts),ONE))
            yield 'CA+',plus(t,v)
            if 6*i!=m:yield 'CA-',minus(t,v)
        for j,u in enumerate(b,1):
            v=sqrt(minus(plus(u,ts),ONE));yield 'CB+',inv(plus(t,v))
            if 6*j!=n:yield 'CB-',inv(minus(t,v))
def collinear(m,n,s,L):
    dirs=Counter((2*L*i//m)%L for i in range(m))
    dirs.update((2*L*j//n+s)%L for j in range(n))
    return max(dirs.values())>=3
def count(m,n,s,L,r):
    rsq=times(r,r);total=plus(ONE,rsq)
    palette=list(chords(m))+[times(rsq,a) for a in chords(n)]
    palette.extend(minus(total,scale(times(r,cosine(j,L)),2)) for j in range(s,L+1,2))
    end=None;nr=0
    for u,v in sorted(palette,key=lambda x:x[1]):
        if end is None or u>end:nr+=1;end=v
    return nr
def main():
    old=Counter();margin=None;extras={}
    for m,n in [(m,n) for m in range(3,65) for n in range(3,65) if m+n>=16]+[(n,n) for n in range(65,72)]:
        L=lcm(m,n);target=(m+n)//2
        if max(m,n)<=64 and (L+1)//2>=target:
            old['all_angles_by_cross_count']+=1;continue
        row=Counter();minimum=None
        for shift in (0,1):
            if collinear(m,n,shift,L):
                if max(m,n)<=64:old['reflection_case_collinear']+=1
                else:row['shift_origin_triple']+=1
                continue
            if max(m,n)<=64 and len(range(shift,L+1,2))>=target:
                old['reflection_case_cross_count']+=1;continue
            if max(m,n)<=64:old['reflection_case_requiring_radii']+=1
            for kind,r in gen(m,n,shift,L):
                if r[1]<=0 or r[0]>=E:continue
                assert 0<r[0]<=r[1]<E,(m,n,shift,kind,r)
                b=count(m,n,shift,L,r)
                assert b>=target,(m,n,shift,kind,b)
                if max(m,n)<=64:
                    old['interval_radius_tests']+=1;margin=b-target if margin is None else min(margin,b-target)
                else:row[kind]+=1;minimum=b if minimum is None else min(minimum,b)
        if m>=65:extras[m]={'counts':row,'minimum':minimum}
    print(json.dumps({'scale_exponent':180,'pi_dyadic_endpoints':PI,'through64':old,'smallest_margin':margin,
                      'equal_orders_65_to_71':extras},sort_keys=True))
if __name__=='__main__':main()
