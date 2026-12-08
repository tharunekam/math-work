"""Verify the strict angle inequalities for all real 487/500 <= t < 1."""
from math import comb
from fractions import Fraction
import json
from pathlib import Path

def trim(p):
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p
def add(p,q):
    return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))])
def scale(p,k):
    return trim([k*x for x in p])
def sub(p,q):
    return add(p,scale(q,-1))
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return trim(out)
def sq(p):
    return mul(p,p)
def div_one_minus_t(p):
    q=[p[0]]
    for x in p[1:-1]:
        q.append(q[-1]+x)
    assert q[-1]==-p[-1]
    return q

def positive_coefficients(q):
    # (500(1+s))^m q((487+500s)/(500(1+s))).
    m=len(q)-1
    result=[0]*(m+1)
    for i,x in enumerate(q):
        for j in range(i+1):
            for k in range(m-i+1):
                result[j+k]+=x*comb(i,j)*487**(i-j)*500**(j+m-i)*comb(m-i,k)
    assert min(result)>0
    return result

one=[1]
a=[-1,0,2]
d=[0,-6,0,8]
D=[0,2]
old=[0,10,0,-40,0,32]
q=sub(d,one)
c2=sub(scale(sq(a),2),one)
b=sub(scale(mul(sq(a),a),4),scale(a,3))
c=add(sub(scale(mul(sq(sq(a)),a),16),scale(mul(sq(a),a),20)),scale(a,5))
polys={
    'positive_d_minus_one':q,
    'three_cosine':b,
    'secondary_beyond_disk':sub(add(add(one,sq(q)),scale(mul(q,c2),2)),scale(sq(sub(d,a)),4)),
    'diameter_exceeds_old':sub(mul(D,q),old),
    'diameter_exceeds_one':sub(mul(D,q),one),
    'third_shell_below_inner':sub(mul(q,sub(b,c)),sq(sub([2],d))),
    'two_radii_separate':add(mul(D,sub(D,[2])),scale(sub(mul(a,sub(D,one)),b),2)),
}
# theta=pi/h, h>=7, t=cos(theta/2)>=1-(pi/14)^2/2 > 487/500.
assert 1-Fraction(63,20*14)**2/2 > Fraction(487,500)
expected=json.loads(Path(__file__).with_name('odd-regular-hull-polynomials.json').read_text())
for name,p in polys.items():
    r=p
    order=0
    while sum(r)==0:
        r=div_one_minus_t(r)
        order+=1
    check={'polynomial':p,'one_minus_t_power':order,'quotient':r,'positive_coefficients':positive_coefficients(r)}
    stored=expected[name]
    for field in ['polynomial','quotient','positive_coefficients']:
        assert list(map(int,stored[field]))==check[field],(name,field)
    assert stored['one_minus_t_power']==order
    print(name,order,len(r),'all coefficients strictly positive')
