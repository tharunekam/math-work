# Sharp cumulant bounds under positive exponential tilting of square assignments

Let \(C=C_{k,k,k}\) denote the minimum assignment cost on a square with independent unit-rate exponential edge costs. Write \(Y=kC\), \(M(x)=\mathbb E e^{xY}\), and \(K(x)=\log M(x)\). Under the tilted law \(dP_x=e^{xY}dP/M(x)\), let
\[
G_r(x)=\frac{(1-x)^r}{(r-1)!}\kappa_r^{(x)}(Y),\qquad r\ge1,\quad 0\le x<1.
\]
Equivalently, if the original cost \(C\) is tilted by \(e^{tC}\), then \(x=t/k\) and the numerator is \((k-t)^r\kappa_r^{(t)}(C)\).

**Theorem.** For each side \(2\le k\le20\), \(G_r(x)\) increases strictly with the tilt at every order, and it increases strictly with the order at every tilt. The minimum over all orders and tilts equals \(k\sum_{j=1}^{k}j^{-2}\) and occurs only at \(r=1,x=0\). The sharp supremum is \(L=2k-1\). Both \(r\to\infty\) and \(x\uparrow1\) approach this supremum, uniformly in the other variable. At \(k=1\) the exponential law gives \(G_r(x)=1\) identically.

The input is the strict increase and exponential convergence of \(H_j=G_j(0)\) proved on these nineteen squares. The rational matching transform and the formula for its mean come from Johan Wästlund's [paper](https://arxiv.org/html/2602.07563v1). The finite-board signs, root separation and endpoint constants at zero tilt are recorded in the [square certificate](SquareStrictIncrease.md).

## A negative-binomial average

The unit disk is free of zeros and poles of \(M\). Since \(M(0)=1\), the analytic logarithm there has Taylor coefficients \(H_j/j\). The tilted cumulant is \(K^{(r)}(x)\). Termwise differentiation gives
\[
G_r(x)=\sum_{m=0}^{\infty}\binom{m+r-1}{m}(1-x)^r x^m H_{m+r}.
\]
These weights sum to one. Let \(N_r(x)\) count the total failures before \(r\) successes, each trial succeeding with probability \(1-x\). Then \(G_r(x)=\mathbb E H_{r+N_r(x)}\).

Couple all tilts using the same uniforms for the \(r\) independent geometric failure counts. Increasing \(x\) increases each count, with positive probability of a strict increase for any two distinct tilts. The strict inclusion of the initial order in \(r+N_r\) also gives strict order monotonicity when one more geometric count is added. For \(x=0\), the index is exactly \(r\). For fixed \(r\), the index tends to infinity in probability as \(x\uparrow1\). Boundedness and convergence of \(H_j\) give the tilt limit. The two uniform statements follow from
\[
\sup_{0\le x<1}(L-G_r(x))=L-H_r,\qquad
\sup_{r\ge1}(L-G_r(x))=L-G_1(x).
\]

## The approach to the pole

At fixed order put \(D_r(x)=(L-G_r(x))/(1-x)^r\). The same average gives
\[
D_r(x)=\sum_{m\ge0}\binom{m+r-1}{m}(L-H_{m+r})x^m .
\]
Every coefficient is positive. The exponential convergence of \(H_j\) from the square certificate gives this series a radius of convergence strictly larger than one. Every derivative of \(D_r\), including the value itself, is strictly positive on \([0,1]\). In particular
\[
 L-G_r(x)=A_{r,k}(1-x)^r+O((1-x)^{r+1}),\qquad
 A_{r,k}=D_r(1)>0.
\]
Write \(Q(x)=(1-x)^L M(x)\). The physical transform has a pole of order \(L\) at one, so \(Q(1)>0\). Differentiating \(K=-L\log(1-x)+\log Q\) gives \(A_{r,k}=-(\log Q)^{(r)}(1)/(r-1)!\). This expression computes the rational constants directly at the pole. For all nineteen boards the first two exact values are
\[
 A_{1,k}=n^2,\qquad A_{2,k}=n^4+n(n-1)(2n+1),\qquad n=k-1.
\]
The accompanying exact recurrence check verifies these two formulas for \(2\le k\le20\). At side two the full formula is \(G_r(x)=3-((1-x)/(2-x))^r\), with \(A_{r,2}=1\).

## Consequences for the transform and the tilted law

Integrating \(K'(x)=G_1(x)/(1-x)\) gives the strict bounds
\[
 (1-x)^{-H_1}<M(x)<(1-x)^{-L}\qquad(0<x<1).
\]
The slope at zero forces the lower exponent \(H_1\). The pole at one forces the upper exponent \(L\). The rescaled tilted cost \((1-x)Y\) converges in law and in every positive integer moment to a gamma variable of shape \(L\) and unit scale. Indeed its moment generating function at any fixed real \(s<1\) equals \(M(x+s(1-x))/M(x)\) and tends to \((1-s)^{-L}\). The cumulant limits \(G_r(x)\to L\) give the moment limits directly.

## Exact checks

The script reconstructs the rational transform from Wästlund's physical recurrence. It evaluates the logarithmic derivatives at each tilt by shifting the numerator polynomial, taking its Newton power sums, and removing the denominator pole powers with their exact multiplicities. It also removes all unit poles and evaluates \(A_{r,k}\) at one. An independent check encloses each directly computed tilted cumulant between partial negative-binomial averages using \(H_{r+12}\) and \(L\) for the remaining mass.

Across sides 2 through 20, six rational tilts and orders 1 through 8, the checks cover 912 exact enclosures, 760 strict tilt comparisons, 798 strict order comparisons and 760 strict increases of the endpoint quotient. The continuum and all-order conclusions follow from the analytic argument. [Checker](check_positive_tilts.js) · [Exact per-board results](evidence/positive-tilt-cumulants.json)
