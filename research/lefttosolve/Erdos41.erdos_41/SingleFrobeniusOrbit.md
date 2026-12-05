# A single Frobenius orbit for every infinite unit-affine cubic Bose threading

Let S be an infinite set of nonnegative integers. Suppose every finite prefix of S can be assigned injectively to the logarithms of a cubic Bose–Chowla line, up to an affine transformation of the exponents with a unit multiplier modulo q³−1. The base field, primitive generator, multiplier and line can vary between prefixes. There exist a prime p, integers c,m and a positive integer d, with p coprime to dm and m>0, such that

    S ⊆ {c/d} ∪ {(c+m p^k)/d : k≥0}.

One retains only nonnegative integer entries in this display. In particular a single geometric progression about a rational center suffices for all exponents simultaneously. Any S with gcd of its differences equal to one has the same conclusion for *arbitrary* output multipliers, because their gcd with the modulus eventually divides one. For a general gcd the earlier finite-phase reduction gives a finite union of such orbit sets and finitely many isolated points.

## The function field associated with the cubic line

Translate the least element of S to zero; this only shifts the conclusion's center. Fix a positive r∈S. Let x be the primitive generator after absorbing the invertible multiplier and y=x^q its Frobenius conjugate at each stage. All x^a with a in the prefix belong to one affine F_q-line containing 1 and x^r. Consequently

    (y^a−1)(x^r−1) = (x^a−1)(y^r−1).

The orders of x,y and y/x tend to infinity with q. Diagonalize the truth values of all polynomial equations in x,y with integer coefficients along a cofinal subsequence, and quotient the integer polynomial ring by the eventually vanishing polynomials. This is a domain. In its fraction field the same identities hold for every a∈S, and each of x,y,y/x has infinite multiplicative order. In particular C=(y^r−1)/(x^r−1) is nonzero and different from one. If the characteristics were unbounded, a subsequence could give a characteristic-zero field. Then the three-term simple recurrence y^a−C x^a=1−C has no infinite arithmetic progression of zeros by the Vandermonde determinant. The characteristic-zero Skolem–Mahler–Lech theorem makes the zero set finite, which is impossible. Use a cofinal subsequence in one fixed characteristic p.

Extend the constants to k, an algebraic closure of F_p, in an algebraic closure of the limiting field. Each of x and y is transcendental over k by its infinite multiplicative order. The equation for a third element a distinct from 0,r is a nonzero two-variable polynomial equation (the distinct exponents 0,r,a give different cross monomials). Thus L=k(x,y) has transcendence degree one over k. With A=−C/(1−C) and B=1/(1−C), every a∈S satisfies

    A x^a + B y^a = 1.                                             (1)

## An infinite residue descent forces a rational center

A one-variable function field L over a perfect field k has [L:L^p]=p. Indeed, for x transcendental and L finite over k(x), compare the tower from k(x^p) via k(x) with the tower via L^p, using Frobenius to identify [L^p:k(x^p)] with [L:k(x)]. Choose u outside L^p and define a derivation D by Du=1, with coefficients L^p constant. Since L=L^p(u) has basis 1,u,…,u^(p−1), the kernel is exactly L^p.

For a residue j modulo p, write a=j+pb in (1). The two unknowns U=x^(pb), V=y^(pb) obey the linear equations

    (A x^j)U + (B y^j)V = 1,
    D(A x^j)U + D(B y^j)V = 0.

If the second row is nonzero and a solution exists, the rows are independent: a scalar multiple of the first row must have the same scalar multiplying its right side. Thus U is uniquely determined and determines b because x has infinite order. Some residue class contains infinitely many solutions. For that class A x^j and B y^j must belong to L^p. Take their pth roots in L; after taking the pth root of (1), the infinitely many corresponding b satisfy the same form of equation with new nonzero coefficients. Repeat.

After n descents one has compatible r_n modulo p^n with

    A x^(r_n) ∈ L^(p^n),   B y^(r_n) ∈ L^(p^n).

Let r∞∈Z_p be their limit. For every discrete place v of the one-variable function field,

    v(A)+r∞ v(x)=0,   v(B)+r∞ v(y)=0 in Z_p.

Indeed these equalities modulo p^n follow from the divisibility of all orders of zeros and poles of p^n-th powers. At a pole of the nonconstant x, the first equality identifies r∞ with the rational number −v(A)/v(x). Write this number c/d in lowest terms, with d>0. Its p-adic integrality implies p does not divide d.

Both A^d x^c and B^d y^c have order zero at every place of L, so belong to k×. This uses the elementary function-field fact that a nonconstant function has a pole, or equivalently that a regular function on a connected smooth projective curve is constant.

## There is only one possible prime-to-p part

In an algebraic extension choose X,Y with X^d=x and Y^d=y. Since the constants are algebraically closed, α=A X^c and β=B Y^c lie in k×. For **every** solution a of (1), even those outside the residue classes selected during descent, the integer n=d a−c satisfies

    α X^n + β Y^n = 1.                                              (2)

Set n=0 aside. For n≠0 write n=m p^s, where m is a signed integer prime to p. Taking p^s-th roots in (2) gives

    α_s X^m + β_s Y^m = 1,   α_s,β_s ∈ k×.

In the one-variable field k(X,Y) take a derivation D with kernel precisely k(X,Y)^p. At least one of DX,DY is nonzero, since X and Y generate the field over k. Write U=DX/X and V=DY/Y. Differentiation gives

    α_s X^m U + β_s Y^m V = 0

after dividing by m. One cannot have U=V: that would give U=V=0 by the first equation. Also V≠0, since otherwise U=0 as all other factors in its term are nonzero. Solving yields

    X^m = [V/(V−U)] / α_s.

The bracketed rational function does not depend on s or m. Two different prime-to-p parts would therefore make a nonzero power of X a constant in k, contradicting transcendence. Consequently a single m works for every nonzero n in (2). The infinitely many nonnegative unbounded a force m>0. This proves the claimed containment. In fact, for the full recurrence zero set the exponents s satisfying (2) are periodic modulo a positive integer, since α and β lie in a finite subfield of k. Intersecting with the integrality condition d|(c+m p^s) preserves periodicity because gcd(d,p)=1.

The finite-phase statement for nonunit multipliers follows from BoseChowlaIntegerThreading.md: on a cofinal subsequence gcd(u,q³−1) is a fixed divisor of the gcd of the integer differences, and dividing out this gcd leaves finitely many unit-affine exponent phases. Stabilize their finite coloring, apply the unit case to each infinite color and restore the integer scaling.

## An arithmetic test for prescribed anchors

If a<b<e are three noncentral entries, ordered by increasing Frobenius exponent, put H=p^(j−i) and K=p^(k−j) for their two positive exponent gaps. Then

    (e−b)/(b−a) = H(K−1)/(H−1).

This forces e−b>b−a. If the center itself is present as the smallest point, subsequent positive distances from it are p-powers times one fixed constant. For the anchors 0,1,4 with a noncentral smallest point the equation gives H(4−K)=3, so H=K=3, p=3 and the center is −1/2. The discriminant obstruction excludes that normalized case. A central smallest point instead forces p=2. The exact further characteristic-two test and realization of precisely the powers of four appear in AnchoredBoseThreading.md.

For a general B3 set, the existence of a cubic-cloud representation of its prefixes is an additional hypothesis. This structure theorem for that construction class does not decide Erdős 41.
