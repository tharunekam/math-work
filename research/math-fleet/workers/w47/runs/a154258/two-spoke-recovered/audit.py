#!/usr/bin/env python3
"""Exact integer certificate for determinant budgets; no floating arithmetic."""
from fractions import Fraction as F
from math import gcd
from itertools import product

def fib(k):
    a,b=0,1
    for _ in range(k): a,b=b,a+b
    return a

def det(k):
    assert k%2==0 and k>0
    return fib(k-1)+fib(k+1)-2

def power_ge(a,b,c,d):
    """Return a**b >= c**d for positive rationals a,c and rational b,d."""
    a,b,c,d=map(F,(a,b,c,d))
    m=b.denominator*d.denominator//gcd(b.denominator,d.denominator)
    l=int(b*m); r=int(d*m)
    return a.numerator**l*c.denominator**r >= c.numerator**r*a.denominator**l

def first_candidates(D,k):
    return [2*((j+1)//2)*D+(-1 if j%2 else 1) for j in range(1,k+1)]

def int_prod(seq):
    r=1
    for x in seq: r*=x
    return r

# Any k distinct eligible odd primes have product >= first k odd candidates.
for q in (7,11,13):
    k=(3*q)//7+1
    assert int_prod(first_candidates(q,k))**2>det(6*q)
    print(f'q={q}: excludes k={k}, hence k/q <= {F(k-1,q)}')
assert power_ge(33,F(6,7),F(13,8),6)
assert power_ge(153,F(32,49),F(13,8),6)
print('Matching theorem: k_q/q <= 3/7; k_qr/(qr) < 16/49, all distinct q,r>=7.')

# If k >= alpha D, p_j >= j(D-1) and k! >= (k/3)^k imply
# (product p_j)^2 >= ((D-1)*alpha*D/3)^(2 alpha D).
# Compare this with the upper bound (13/8)^(6D).
alpha=[F(3,7),F(11,40),F(17,100),F(3,25)]
for a in (2,3,4):
    D0=7**a; A=alpha[a-1]; base=F(D0-1)*A*D0/3
    assert power_ge(base,2*A,F(13,8),6)
    print(f'Nested star level {a}: k_D/D < {A}, all D=q^{a}, q>=7.')
assert sum(alpha)<1
print('Nested star four-level total:',sum(alpha))

# General bounded-degree, bounded-exponent LLL table. Q>=2^m; log(2)>2/3,
# log(phi)<1/2; singleton budget u=3B H_A/(8m), edge v=3B J_A/(8m).
def budgets(B,A,m):
    H=sum(F(1,a) for a in range(1,A+1))
    J=sum(F(1,a+b) for a,b in product(range(1,A+1),repeat=2))
    return F(3*B,8*m)*H,F(3*B,8*m)*J

def passes(B,A,Delta,m):
    u,v=budgets(B,A,m)
    if u>=1:return False
    if Delta==0:return True
    if Delta==1:return v<(1-u)**2
    x=F(1,2*Delta-1)
    return v<(1-u)**2*x*(1-x)**(2*Delta-2)

print('General threshold m (all spoke primes >=2^m); B,A,Delta,m,u,v:')
for B,A,Delta in product((6,12,18),(1,2,3,4),(0,1,2,3,5)):
    m=1
    while not passes(B,A,Delta,m):m+=1
    assert passes(B,A,Delta,m) and (m==1 or not passes(B,A,Delta,m-1))
    u,v=budgets(B,A,m)
    print(B,A,Delta,m,u,v)
