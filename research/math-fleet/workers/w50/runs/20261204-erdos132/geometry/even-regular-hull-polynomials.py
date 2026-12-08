"""Check all signed gaps for regular even hulls as exact univariate polynomials."""
from math import comb
from pathlib import Path
import json

def trim(p):
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p
def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j]+=x*y
    return trim(z)

den=[5,10,1]
def raise_den(p,i,k):
    for _ in range(k-i):
        p=mul(p,den)
    return p
def mult(x,y):
    return mul(x[0],y[0]),x[1]+y[1]
def add(x,y):
    k=max(x[1],y[1])
    p,q=raise_den(*x,k),raise_den(*y,k)
    return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))]),k
def scale(x,k):
    return [v*k for v in x[0]],x[1]
def sub(x,y):
    return add(x,scale(y,-1))
def sq(x):
    return mult(x,x)

one=([1],0)
a=([5,2,1],1)
R=([5,-2,-3],1)
c=sub(scale(sq(a),2),one)
b=sub(scale(mult(sq(a),a),4),scale(a,3))
r=sub(scale(a,2),one)
E=add(add(one,sq(R)),scale(mult(R,b),2))
L=add(add(one,sq(r)),scale(mult(r,c),2))
diam=scale(sq(R),4)
second=mult(diam,sq(a))
goals={
    'all_single_distances':add(sub(one,sq(R)),scale(mult(R,sub(c,mult(a,R))),2)),
    'junction_above_hull':sub(E,scale(sq(c),4)),
    'junction_below_second_inner':sub(second,E),
    'midpoint_above_second_inner':sub(L,second),
    'midpoint_below_diameter':sub(diam,L),
}
expected=json.loads(Path(__file__).with_name('even-regular-hull-polynomials.json').read_text())
for key,(raw,k) in goals.items():
    p=raw[:]
    zeros=0
    while p[0]==0:
        p.pop(0)
        zeros+=1
    m=len(p)-1
    coeff=[sum(p[i]*5**(m-i)*comb(m-i,j-i) for i in range(j+1)) for j in range(m+1)]
    assert min(coeff)>0
    check=expected[key]
    assert list(map(int,check['numerator']))==raw and check['denominator_power']==k
    assert list(map(int,check['quotient']))==p and check['zero_power']==zeros
    assert list(map(int,check['positive_coefficients']))==coeff
    print(key,zeros,k,len(coeff),'strictly positive')
