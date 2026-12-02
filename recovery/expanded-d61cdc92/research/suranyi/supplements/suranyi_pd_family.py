#!/usr/bin/env python3
"""Exact supplemental certificate for Masoumi's Suranyi matrix conjecture.

Source: https://mathoverflow.net/questions/180293/determinant-inequality-involving-hermitian-positive-definite-matrices?noredirect=1
Conjecture 3, update July 22, 2026. This strengthens the existing counterexample
without changing the original target or claiming a new Lean verification.

For each m >= 8 take m-2 copies of X=diag(55,70), Y=[[21,30],[30,46]],
Z=[[21,-30],[-30,46]], in that order. Y and Z have eigenvalues 1 and 66,
so all the matrices are strictly positive definite over C.
Define D(m)=tr((sum A)(sum A**(m-1))) - (m-1)*sum tr(A**m)
            - m*tr(product A). All traces here are real.
Direct expansion, using Y=I+5*u*u^T and Z=I+5*v*v^T with u=(2,3),
v=(2,-3), yields
13*D(m) = (18590-3328*m)*55**(m-2) + (4212*m-40040)*70**(m-2)
        + (20328-1056*m)*66**(m-2) + 1524*m-1582.
The finite values D(8),D(9),D(10) are positive. For 11<=m<=19 the
66 term is positive, and 70**(m-2)>=3*55**(m-2). The coefficient
4212*m-40040 is positive, and 3*(4212*m-40040)+(18590-3328*m)
=9308*m-101530>0. For m>=20 the 66 coefficient is negative, hence
replacing 66**(m-2) with 70**(m-2) gives a lower bound. The combined
coefficient is 3156*m-19712. Since 55**(m-2) <= (11/14)*70**(m-2),
the first three terms are at least ((7576*m-71478)/14)*70**(m-2)>0.
The constant term is positive in all these cases. This proves D(m)>0
for EVERY integer m>=8. No minimal-m claim. No Lean checker receipt.

The program below independently replays the formula with ordinary
integer matrix operations, verifies finite cases and the endpoints of
the linear/exponential bounds. The algebra above, not finite testing,
is the proof for all m>=8. Standard library only.
"""
from math import prod

I = (1, 0, 0, 1)
O = (0, 0, 0, 0)
X = (55, 0, 0, 70)
Y = (21, 30, 30, 46)
Z = (21, -30, -30, 46)


def add(A, B):
    return tuple(a + b for a, b in zip(A, B))


def mul(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def power(A, n):
    ans = I
    while n:
        if n % 2:
            ans = mul(ans, A)
        A = mul(A, A)
        n //= 2
    return ans


def trace(A):
    return A[0] + A[3]


def det(A):
    return A[0]*A[3] - A[1]*A[2]


def dense(m):
    A = [X]*(m-2) + [Y,Z]
    S = O
    T = O
    P = I
    for a in A:
        S = add(S,a)
        T = add(T,power(a,m-1))
        P = mul(P,a)
    lhs = trace(mul(S,T))
    rhs = (m-1)*sum(trace(power(a,m)) for a in A) + m*trace(P)
    return lhs,rhs


def polynomial_gap13(m):
    n = m-2
    return ((18590-3328*m)*55**n + (4212*m-40040)*70**n
            + (20328-1056*m)*66**n + 1524*m-1582)


def replay():
    for a in [X,Y,Z]:
        assert a[1] == a[2] and a[0] > 0 and det(a)>0
    assert trace(Y)==trace(Z)==67 and det(Y)==det(Z)==66
    for m in range(2,65):
        l,r=dense(m)
        assert 13*(l-r)==polynomial_gap13(m),m
    assert dense(8)==(33813417885223888,33812404238807008)
    for m in [8,9,10]:
        l,r=dense(m)
        assert l>r
        print(f'm={m}: L-R={l-r}')
    # For the first range, coefficients and comparison bounds at endpoints.
    assert 4212*11-40040>0 and 20328-1056*19>=0
    assert 70**9>3*55**9 and 9308*11-101530>0
    # For the second range, negative C, negative A and positive lower bound.
    assert 20328-1056*20<0 and 18590-3328*20<0
    assert 7576*20-71478>0
    assert 1524*8-1582>0
    print('PASS: positive definiteness, 63 formula checks, finite cases and bound endpoints.')


if __name__=='__main__':
    replay()
