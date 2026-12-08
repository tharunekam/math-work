# Optimal all-order constants on the first twenty perfect-matching squares

On each perfect-matching square of side \(2\le k\le20\), the sequence
\[
     H_p=\frac{k^p\kappa_p(C_{k,k,k})}{(p-1)!},\qquad p=1,2,\ldots,
\]
is **strictly increasing** and tends to \(2k-1\). Consequently its exact infimum is \(k\sum_{j=1}^k j^{-2}\), attained only at \(p=1\), and its supremum is \(2k-1\), approached through finite orders. In the coordinates of Wästlund’s proposed two-sided inequality the optimal board-specific constants are
\[
 \left(\sum_{j=1}^{k}j^{-2}\right)\frac{(p-1)!}{k^{p-1}}
 \ \le\ \kappa_p(C_{k,k,k})\
 <\ \left(2-\frac1k\right)\frac{(p-1)!}{k^{p-1}}.
\]
At \(k=1\) the exponential distribution has \(H_p=1\) at every order. At \(k=2\), \(H_p=3-2^{-p}\) directly from the [rank-two transform](IndependentMatchingLawReview.md). The mean identity for the lower endpoint is the known square assignment formula, Wästlund (2026), equation (3).

## Dominance of the first numerator zero in the successive difference

For \(3\le k\le20\), the [earlier origin-disk theorem](../FINITE_SQUARE_ORIGIN.md) isolates one simple positive numerator zero \(r\) inside the closed disk of radius \(R_0=1+1/[k(k-2)]\); every other numerator zero has strictly larger modulus than \(R_0\). The [stable recurrence](StableSquareCumulants.md) already proves \(R=1+1/q<r\) with \(q=2k^2\). With \(d=k(k-1)/2\), write \(b=1/r\). Every nonunit denominator reciprocal is at most \(1/R_0\). Indeed the largest such reciprocal is attained at \(i=k-1,j=1\), and equals \(k(k-2)/(k-1)^2\): for fixed \(i<k\) the ratio \(k(i-j)/[(k-j)i]\) decreases with \(j\), and at \(j=1\) it increases with \(i\). There are \(2k-1\) exact unit factors.

In the pole and zero formula for \(H_p\), the simple positive zero contributes \(-b^p\). It therefore contributes \((1-b)b^p\) to \(H_{p+1}-H_p\). Each remaining zero term has absolute difference at most \(2R_0^{-p}\), and each remaining denominator term at most \(R_0^{-p}\). Their combined absolute value is bounded by \(3dR_0^{-p}\). The same estimates without differencing show \(H_p\to2k-1\).

Exact integer sign bisection gives \(r\le r_U<R_0\). Put \(h=\lceil r_U/(R_0-r_U)\rceil\), and choose the least integer \(e\) with \(2^e>3d(q+1)\). Since \(R_0/r_U\ge1+1/h\) and \((1+1/h)^h\ge2\), for every \(p\ge he\),
\[
  3dR_0^{-p} < \frac{r_U^{-p}}{q+1} < (1-b)b^p .
\]
Thus \(H_{p+1}-H_p>0\) throughout this infinite range.

## Finite strict signs with certified rounding

The same integer code that verifies the original two interval bounds has a strict-increase mode. It reconstructs the numerator from the physical recurrence, checks the signs at \(R\) and \(R_0\), and performs eight exact sign bisections. For each \(p\le he\) it computes the denominator power sum and the Newton zero power sum with the residual bound in [StableSquareCumulants.md](StableSquareCumulants.md). This mode chooses \(U>2^{144}(he)(d+1)^2(q+1)^d\) and \(U>2^{145}(he)k(k+1)/2\). The error in each \(H_p\) is strictly below \(2^{-143}\), and hence the error in the difference of two successive computed values is below \(2^{-142}\). Each computed difference is required to exceed \(2^{-140}\). All tests are integer comparisons. The finite signs cover \(1\le p<he\), abutting the analytic tail.

The [per-board certificate](evidence/square-strict-increase.json) reports the exact rational upper root bracket and the least finite increment in scaled integer coordinates. At side 20 the tail starts at \(p=25{,}954\). The smallest finite difference occurs at \(p=25{,}953\); its computed value times \(2^{128}\), rounded down, equals \(7{,}522{,}963{,}436{,}912\). Run `node check_square_stable.js --strict-increase 3 4 ... 20`, replacing the ellipsis by the intervening integer ranks. The default command retains its original outputs for all 18 boards.

[Wästlund’s cumulant discussion](https://arxiv.org/html/2602.07563v1#S4.SS2) states the original bounds with constants one and two. The finite square separation used above and the exact physical transform are earlier results. The consecutive-order signs and the optimal two constants follow from the argument here.
