# Marked ordinates in the ratio eight

For positive primitive integral \(a<b<c\), the existence of positive marks with ordinates \(y,8y\) forces \(a=1\) and inputs \(x,4x+1\). For all \(1\le x\le100000\), there are no such marks, irrespective of the coefficient heights. No three rational functions of \(x\) with distinct positive integral coefficient values can realize these marks for infinitely many positive integers \(x\).

## The affine relation between the inputs

Put \(G(x)=((x+1/a)(x+1/b)(x+1/c))^{1/3}\) and \(e(x)=G(x)-x\). The expression for \(G'(x)\) is the geometric mean of the positive numbers \(x+1/a,x+1/b,x+1/c\) times the arithmetic mean of their reciprocals. Strict AM–GM gives \(G'(x)>1\), and expansion at infinity gives \(e(x)\to(1/a+1/b+1/c)/3\). Also \(e(x)>0\).

More generally, if the ordinates have ratio \((s/t)^3>1\) in lowest terms, set \(p=s^2,q=t^2\). For inputs \(x<u\) we have \(qG(u)=pG(x)\), giving
\[
  0<qu-px < (p-q)(1/a+1/b+1/c)/3 .
\]
The left inequality follows because every factor ratio is less than \(u/x\); the right follows because \(e(u)>e(x)\). Consequently \(a<p-q\).

For ratio eight, \(p=4,q=1\). The sum of the three reciprocals is less than two, so necessarily \(u=4x+1\) and that sum exceeds one. For \(a\ge2\) the only possible triples are \((2,3,4),(2,3,5)\). Their polynomials \(F(4x+1)-64F(x)\) equal \(-96x^2-44x-4\) and \(-48x^2+8x+8\), respectively, both negative at positive integral \(x\).

## Finite all-partners test

For \(a=1\) put \(X=4x\), \(A=5X+2\), \(B=3X^2+13X-2\). Multiplying out gives
\[
 (Ab-B)(Ac-B)=(X+2)(X+4)(3X+4)^2 .
\]
Indeed the original equality is \((Ab-B)c=Bb+15X+62>0\). Both factors on the left are positive. Every proper divisor strictly below the square root of the right side thus determines at most one sorted pair. The verifier factors just the three indicated linear integers. Across the first 100000 input values it checks 245790725 divisors, and 20364 satisfy the first congruence. There are 11504 distinct raw coefficient pairs satisfying the scaling identity, with the count taken across the input values. Exact square roots exclude every one. The raw positive control \((1,5,51),x=1\) verifies the scaling identity with \(F(1)=624\).

## All rational functions of the smaller input

A rational function over \(\mathbf Q\) taking integer values at infinitely many positive integers is a polynomial. Indeed its polynomial quotient has a fixed common coefficient denominator and the proper rational remainder tends to zero. Eventual integrality then forces that remainder to vanish infinitely often. A varying ordering of finitely many rational coefficient functions is eventually constant. The preceding results force the first coefficient identically one.

Set \(A'=10x+1\), \(B'=24x^2+26x-1\). The polynomials \(P=A'b-B'\) and \(Q=A'c-B'\) satisfy
\[
 PQ=32(x+1)(2x+1)(3x+1)^2 .
\]
At \(x=-1/10\) both have value \(84/25\). Assigning the four irreducible factors to \(P,Q\) up to interchange leaves six possibilities. The value at \(-1/10\) uniquely determines each multiplicative constant. The verifier constructs every polynomial and exhausts the finite residue classes modulo the least common multiple of its coefficient denominators. Only two unordered pairs permit integral coefficients at any positive integer.

* For \(x\equiv13\pmod{15}\) one pair is \(b=(12x+19)/5, c=(12x^2+28x+17)/3\). Its value \(F(x)\) is \((3x+1)^2(x+1)(4x+5)(2x+1)(2x+3)/15\). The four linear factors after the explicit square are units modulo five, giving odd valuation.
* For \(x\equiv16\pmod{21}\) the other pair is \((60x+41)/7,(10x+11)/3\), up to order. A square requires \(21(x+1)(3x+1)(20x+7)(5x+3)(2x+1)\) square. The squarefree kernels of \(1+x,1+2x,1+3x\) must belong respectively to \(\{1,2,13,26\},\{1,3\},\{1,2,7,14\}\). To see this, an odd valuation in a factor must be canceled by a prime of 21 or by another factor; any common prime divides the determinant of the two linear factors. For \(x+1\) the only possible other primes are 2 and 13, and \(x+1\) is coprime to 21. For \(2x+1\) the nonunit determinants contribute only 2 and 3; the factor is odd and coprime to 7. For \(3x+1\) the other determinants contribute only 2 and this factor is coprime to 3. The unchanged paired Pell solver and its checker close all 32 resulting systems. Their only positive solution is \(x=1\), with kernels \((2,3,1)\), outside the required congruence.

Run `node verify-ordinate-ratio-eight.mjs` next to the JSON receipt. It replays the full coefficient search, polynomial allocation and all 32 integral squareclass solves. For the numerical field argument see [the original norm-orbit verifier](../../projective-grids/complete-three-fibers.mjs).
