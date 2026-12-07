# No recurring quartic input in the primitive tangent family

For the family \((1,u+1,u^2)\), with positive integers \(u\equiv3\pmod4\), every rational input function \(X(u)\) of degree at most four that is positive and integral at infinitely many parameters and makes
\[
 (1+X(u))(1+(u+1)X(u))(1+u^2X(u))
\]
a rational square at those parameters is one of
\[
 X(u)=\frac{u-3}{4},\qquad X(u)=u-2.
\]
Here the degree of a polynomial is used after the rational input function has been shown to be polynomial. The earlier [tangent-family classification](TangentTree.md) proves this for degrees at most three and bounds every remaining possible degree by 26. The present calculation excludes degree four. Thus any additional arithmetically recurring input function would have degree from five through 26.

## Rational functions and squarefree degree

A rational function taking integer values at infinitely many unbounded integral arguments is a polynomial. Divide it into a rational polynomial and a proper rational remainder. The polynomial values have a fixed common denominator. At sufficiently large arguments the remainder has magnitude smaller than the reciprocal of this denominator. Integrality then forces both the polynomial value to be integral and the remainder to vanish. Infinitely many such zeros make the remainder identically zero.

Put
\[
 A=1+X,\qquad B=1+(u+1)X,\qquad C=1+u^2X.
\]
For \(\deg X=4\), the product has degree 15. Infinitely many integral arguments with square values require its squarefree part to have degree at most two, by the same Siegel argument used in the earlier classification. Its odd degree makes the squarefree part exactly linear. Its root \(r\) belongs to \(\mathbb Q\). The repeated factors contribute a polynomial square and a nonzero constant scalar.

## Twelve possible parity patterns

The exact polynomial identities
\[
 (u+1)A-B=u,\qquad u^2A-C=u^2-1,\qquad
 u^2B-(u+1)C=u^2-u-1
\]
place every common zero of two factors at the roots of
\(u(u^2-1)(u^2-u-1)\).
The quadratic \(\phi=u^2-u-1\) is irreducible over \(\mathbb Q\), so its conjugate roots have equal multiplicity in each rational polynomial. Away from these roots and \(r\), the multiplicities in each of \(A,B,C\) are even.

Let \(k\ne0\) be the leading coefficient of \(X\). The three factors all have leading coefficient \(k\). Each factor can therefore be written as \(k\) times its indicated monic factors times a monic polynomial square. There are choices
\(\epsilon,\alpha,\beta,\gamma\in\{0,1\}\)
and one factor \(j\in\{A,B,C\}\) for which
\[
\begin{aligned}
 A/k&=u^\epsilon(u-1)^\alpha(u+1)^\beta
       (u-r)^{[j=A]}P^2,\\
 B/k&=u^\epsilon\phi^\gamma
       (u-r)^{[j=B]}Q^2,\\
 C/k&=(u-1)^\alpha(u+1)^\beta\phi^\gamma
       (u-r)^{[j=C]}R^2.
\end{aligned}
\]
Here brackets denote an indicator, and \(P,Q,R\) are monic rational polynomials. If \(r\) coincides with an endpoint, a displayed squared endpoint factor stays in the expression and the corresponding polynomial-square multiplicity decreases. The same representations still cover that case.

Degree parity forces \(\epsilon=1-[j=B]\).
For \(j=A\) or \(j=B\), the pair \((\alpha,\beta)\) is either \((0,0)\) or \((1,1)\).
For \(j=C\), it is either \((1,0)\) or \((0,1)\).
There are two choices of \(\gamma\) in each case. This gives exactly twelve possibilities. The degrees of \(P,Q,R\) are fixed by the total degrees \(4,5,6\).

## Exact elimination

Call the three normalized expressions \(A_0,B_0,C_0\), and put \(h=1/k\).
They must satisfy
\[
 B_0-(u+1)A_0+hu=0,\qquad
 C_0-u^2A_0+h(u^2-1)=0.
\]
Introduce \(z\) and impose \(hz-1=0\), preserving the condition \(h\ne0\).
For each of the twelve patterns, expand these two identities and take all their coefficients. The resulting ideal over \(\mathbb Q\), together with \(hz-1\), is the unit ideal.

The replay first removes a variable only when some equation is linear in that variable with a nonzero rational coefficient. Each such substitution preserves the solution set. It then computes a Gröbner basis over \(\mathbb Q\) in graded reverse lexicographic order. Every basis is exactly \([1]\). Thus none of the twelve patterns has a solution, and a degree-four recurring input is impossible.

Run `python verify-quartic-inputs.py` in this directory. The expected final line is
```text
All 12 degree-four parity patterns give the unit ideal over QQ.
```
