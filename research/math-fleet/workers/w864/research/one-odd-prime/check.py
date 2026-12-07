"""Directly factor quartic successors through the divisor bound, independently of the Lucas proof."""
import json
from math import isqrt,prod,gcd

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))

def odd_support_at_most_one(k):
    while k%2==0:k//=2
    if k==1:return True
    p=next((d for d in range(3,isqrt(k)+1,2) if k%d==0),k)
    while k%p==0:k//=p
    return k==1

def predicted(X):
    cubes={}
    for g in range(2,X+1):
        k=g**3
        if k>X:break
        if odd_support_at_most_one(k):cubes[k]='cube'
    a=1
    while True:
        m=2**(4*a-1)-1;k=2**(3*a+1)*m
        if k>X:break
        if prime(m):cubes[k]='Mersenne'
        a+=1
    return cubes

def main():
    X=12000; expected=predicted(X); tested=0; hits=[]
    for k in range(2,X+1):
        if not odd_support_at_most_one(k):continue
        tested+=1;n=k**4+1
        # The smaller shifted factor is strictly below k²+1.
        rs=[1+k*j for j in range(1,k) if n%(1+k*j)==0]
        assert bool(rs)==(k in expected)
        if rs:hits.append([k,expected[k],rs])
    k=112;n=k**4+1;a=137267445
    assert prod([3361,46817])==n and prime(3361) and prime(46817)
    assert pow(3,k**4,n)!=1 and pow(a,7,n)==1 and a%n!=1
    assert pow(a,k**4,n)==1 and pow(a,65536,n)==22612612
    print(json.dumps({'limit':X,'bases':tested,'shifted_factor_hits':hits,
        'seven_exception':{'n':n,'factors':[3361,46817],'base3_residue':pow(3,k**4,n),
        'order_seven_base':a,'reduced_exponent_residue':pow(a,65536,n)},'original_root_verdict':None},indent=2))
if __name__=='__main__':main()
