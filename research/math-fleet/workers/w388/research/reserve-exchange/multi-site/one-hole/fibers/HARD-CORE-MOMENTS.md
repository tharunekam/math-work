# A half-line moment test for exact optimizer counts

The fixed-core phase minimum in MINIMUM-OPTIMIZERS.md assigns one graph vertex to each of k released prime labels. Write F for the graph of missing pairs, with t edges, and r≥1 for the optimal residual stock. For every finite graph put
\[
Z_F(\lambda)=\sum_{I\ {\rm independent}}\lambda^{|I|},\quad
W_r(F)=\sum_{I\ {\rm independent}}D_r(|I|).
\]
Here D_r(h) counts injections from h labelled rows into r+h sites with the h respective original sites forbidden. The earlier graph reduction identifies the sharp minimum over the abstract linear-ownership systems with \(\min_{|F|=k,e(F)=t} W_r(F)\). It also constructs attaining finite residue partitions. Global extremality of an entire wheel interval is an additional condition.

## Two consecutive clique sizes

Write \(2t=ka+b,\ 0\le b<k\). Suppose \(a+1\mid k-b\) and \(a+2\mid b\). Define \(\ell=(k-b)/(a+1),\ u=b/(a+2)\). Let \(F_*\) be the union of \(\ell\) cliques of order \(a+1\) and \(u\) cliques of order \(a+2\). Its candidate optimum is the explicit integer
\[
C=\sum_{i=0}^{\ell}\sum_{j=0}^{u}
 {\ell\choose i}{u\choose j}(a+1)^i(a+2)^j D_r(i+j).
\]
For \(m=\lfloor(k+1)/2\rfloor\) form the m-by-m symmetric tridiagonal matrix
\[
 (J_m)_{jj}=2j+r+1\quad(0\le j<m),\qquad
 (J_m)_{j-1,j}=(J_m)_{j,j-1}=\sqrt{j(j+r)}\quad(1\le j<m).
\]

* If \(J_m-I\) is positive semidefinite, the minimum equals C. If it is positive definite, \(F_*\) is the unique minimizing missing-pair graph up to isomorphism.
* The sufficient bound \(r\ge1+2\sqrt m\) works for every k and t satisfying the divisibilities.
* For all \(r\ge1\), including smaller r, \(0\le C-\min W_r\le 2^{k+1}/(r+1)!\). For bounded a this gives relative error \(\exp(-\Omega_a(k\log k))\) as k grows, uniformly in r. For example, at \(k=12,t=9,r=5\) the exact minimum is **1,632,458**. The minimizing missing-pair graph has three edges as components and two triangle components.
* For strict positivity there is an integer test. Set \(\Delta_0=1,\Delta_1=r\) and \(\Delta_{j+1}=(2j+r)\Delta_j-j(j+r)\Delta_{j-1}\). Test \(\Delta_j>0\) for all \(1\le j\le m\). These are the leading principal minors of \(J_m-I\).

## The published graph inequality

Sah, Sawhney, Stoner and Zhao, *The number of independent sets in an irregular graph*, JCTB 138 (2019), Theorem 1.7, prove for each \(\lambda>0\)
\[
 Z_F(\lambda)\ge\prod_{v\in V(F)}
 [1+(d_v+1)\lambda]^{1/(d_v+1)},
\]
with equality exactly for unions of cliques. The function
\(\log(1+s\lambda)/s=\int_0^\lambda (1+su)^{-1}\,du\) is strictly convex in s. Replacing integer degrees differing by at least two by two closer integers lowers their log-sum. At fixed degree sum the minimum has \(k-b\) degrees a and b degrees a+1. The divisibility hypothesis realizes both populations in \(F_*\). Consequently \(Z_F(\lambda)\ge Z_{F_*}(\lambda)\) for every \(\lambda\ge0\), strictly at every positive argument unless \(F\simeq F_*\).

Cutler and Radcliffe, *Extremal problems for independent set enumeration*, EJC 18 (2011), Theorem 4.14, previously determined the unweighted minimum \(Z_F(1)\) for \(t\le k\). This includes their matching-and-isolates minimizer for \(t\le k/2\) and their edge/triangle components over the next range. MATCHING-DEFECTS.md gives an injection preserving independent-set size for the matching case, the resulting exact phase functional, and a uniform factorial estimate.

Sources: https://arxiv.org/abs/1805.04021 and https://doi.org/10.37236/656.

## Positive evaluation of the phase weights

Inclusion–exclusion gives \(D_r(h)=\sum_{j=0}^h(-1)^j{h\choose j}(r+h-j)!/r!\). Thus \(W_r(F)=L_r(Z_F)\), where
\[
 L_r(P)=\int_0^\infty P(x-1)x^r e^{-x}\,dx/r!.
\]
The shifted argument ranges down to −1. A pointwise hard-core inequality on nonnegative arguments requires a proof before it can be integrated this way.

For every real polynomial P of degree at most k nonnegative on \([0,\infty)\), the polynomial \(P(y^2)\) is nonnegative on the full real line. Factoring it over the complex numbers expresses it as a sum of two squares of real polynomials of degree at most k (pair complex conjugate roots and halve the multiplicities of the real roots). Average their squares at y and −y. Writing each square root polynomial as \(A(y^2)+y B(y^2)\) gives
\[
 P(\lambda)=\sum A_i(\lambda)^2+\lambda\sum B_i(\lambda)^2,\qquad
 \deg B_i\le \lfloor(k-1)/2\rfloor=m-1.
\]
The integral of an unshifted square in this representation after applying \(L_r\) is nonnegative. For \(\lambda B(\lambda)^2\), expand \(B(x-1)\) in the first m orthonormal Laguerre polynomials for the probability measure \(x^r e^{-x}dx/r!\), with leading coefficients chosen positive. The compression of multiplication by x is exactly \(J_m\) by the Laguerre recurrence. Thus \(L_r(\lambda B^2)=v^T(J_m-I)v\) in the coefficient vector v. A negative eigenvalue conversely produces a degree-\(\le2m-1\) polynomial \(\lambda B(\lambda)^2\) with negative value under \(L_r\). This proves the exact criterion for general half-line nonnegative polynomials. Positive definiteness makes the functional strictly positive on every nonzero such polynomial, establishing the uniqueness assertion for the graph.

In row j the diagonal minus the two possible off-diagonals is at least
\[
 \tfrac12\left[(\sqrt{j+r}-\sqrt j)^2+
  (\sqrt{j+1+r}-\sqrt{j+1})^2\right]
 \ge (\sqrt{m+r}-\sqrt m)^2.
\]
At the last row omitting the absent right neighbor only increases the bound. Gershgorin therefore puts the least node at or above 1 if \(r\ge1+2\sqrt m\). The gamma weight, its orthogonal polynomials and the Jacobi matrix are the classical Gauss–Laguerre formulas. See https://dlmf.nist.gov/3.5 and https://dlmf.nist.gov/18.9.

For arbitrary r, the integral on \(x\ge1\) contributes nonnegatively to \(W_r(F)-C\). On \(0\le x\le1\) both independence polynomials have absolute value at most \(2^k\). Integrating \(x^r/r!\) gives the stated additive error. For bounded a, the candidate has \(h=\ell+u\ge k/(a+2)\) components, and its full-component contribution is at least the number of derangements of h, hence at least \(h!/3\) for \(h\ge2\). This gives the relative estimate.

The result is a mathematical deduction from the cited graph inequality and classical orthogonal-polynomial recurrence. The accompanying exhaustive graph checks and exact integer recurrences validate finite instances.
