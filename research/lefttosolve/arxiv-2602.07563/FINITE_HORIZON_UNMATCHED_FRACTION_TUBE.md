# Positive real tilts below the unmatched fraction on arbitrary rectangles

Let \(C\) be the minimum cost of a size-\(k\) matching on an \(m\)-by-\(n\) board of independent unit-rate exponential entries, \(m>k,\ n\ge k\), and \(Y=(mn/k)C\). Either dimension may serve as the horizon side \(m\). Take \(0\le x<1-k/m\) and put \(\rho=1-k/m-x\). Under the physical tilt by \(e^{xY}\),
\[
 \operatorname{Var}_x Y\le \frac{6k}{\rho^2}(1+5x/\rho)^2.
\]
Consequently the physical transform is nonzero for
\[
 \Re u=x,\qquad |\Im u|\le \frac{\rho}{2\sqrt k(1+5x/\rho)} .
\]
For instance, when the longer dimension is at least \(3k/2\), every compact subinterval of \([0,1/3)\) has a vertical tube of width at least a constant times \(k^{-1/2}\), uniformly over all shorter dimensions including \(k+1\). The direction \(u\) is the normalized argument in \(\mathbb E e^{uY}\).

## Gap marginal and conditional labels

Use the finite-horizon [physical death queue](queue-occupation-transform.md). Independent stage gaps \(E_i\) have exponential rates \(m-i\); label \(j\), born at the start of stage \(j\), has an independent unit exponential lifetime \(H_j\). Its price per unit lifetime in stage \(i\) is \(w_i=mn/[k(n-k+i)]\), and the price drops to \(w_{k+1}=0\) at the terminal horizon. Thus its reward is
\[
 S_j=\sum_{r=j}^k(w_r-w_{r+1})\min\left(H_j,\sum_{\ell=j}^r E_\ell\right),
 \qquad Y\overset d=\sum_j S_j .
\]
This follows by telescoping the prices on each elapsed piece of lifetime. The functions \(S_j\) are jointly concave since the price differences are nonnegative. At fixed gaps and ages, \(0\le\partial_i S_j\le w_i\) if \(j\le i\) and the derivative vanishes otherwise. Here \(\partial_i\) denotes gap differentiation wherever the piecewise linear derivatives exist. Also \(S_j\le A_j=\sum_{r=j}^k w_r E_r\) and \(iw_i\le m\).

Write the tilted gap marginal as a normalized density \(e^{-U(E)}\), with
\[
 U(E)=\sum_i(m-i)E_i-\log\int_{\mathbb R_+^k}
             \exp[-\textstyle\sum_j H_j+x\sum_j S_j(E,H_j)]\,dH .
\]
Prékopa's theorem gives convexity. The same minimum formula extends the potential convexly to all real gap vectors, and bounded slopes justify gap derivatives almost everywhere by dominated differentiation on compact sets. They satisfy \(U_i\ge m-i-xiw_i\ge b=m\rho>0\). Hence the density relative to independent \(\mathrm{Exp}(b)\) gaps is coordinatewise nonincreasing. The covariance inequality for opposing monotone functions under a product law gives stochastic domination for every nonnegative increasing observable. In particular all gap moments below exist. At fixed gaps the tilted label lifetimes are still independent.

Set \(f(E)=\mathbb E_x[Y\mid E]\) and \(\bar A_i=i^{-1}\sum_{j\le i} A_j\). Differentiating each conditional expectation adds \(x\operatorname{Cov}(S_j,\partial_i S_j\mid E)\) to its expected derivative. Since \(0\le S_j\le A_j,\ 0\le\partial_i S_j\le w_i\),
\[
 |\partial_i f|\le i w_i(1+x\bar A_i).
\]
All these statements hold up to marginal-null sets. The conditional variance sum is at most \(\sum_j A_j^2\).

## Variance in logarithmic gap coordinates

In coordinates \(z_i=\log E_i\), the transformed potential is \(U(e^z)-\sum_i z_i\). Its Hessian dominates \(\operatorname{diag}(bE_i)\): the remaining second derivative from the gap-coordinate Hessian is a positive semidefinite congruence. Brascamp–Lieb therefore gives
\[
  \operatorname{Var}_x f\le b^{-1}\mathbb E_x\sum_i E_i|\partial_i f|^2 .
\]
For nonsmooth \(U\) first convolve its global convex extension with a smooth compactly supported positive kernel. Its uniform lower coordinate slopes \(b\) persist and its upper slopes are finite for fixed parameters. The convolved potentials converge uniformly since \(U\) is globally Lipschitz; their gap densities compare with the original by factors tending uniformly to one. Apply the smooth variance inequality first with bounded smooth compactly supported observables in log coordinates. The weighted gradient version follows by local Sobolev approximation and truncation. For this \(f\), both \(f\) and its gap gradient have at most linear growth in the gaps. A smooth cutoff as \(\log E_i\to-\infty\) can instead be avoided by working first with the unrestricted locally Lipschitz observable truncated in value under each smooth log-density; the Brascamp–Lieb inequality on the full space applies to such functions with square-integrable weighted gradient. Passage to the limit is justified by the displayed uniform density comparison and the finite product-gap moments.

Put \(h_j=\sum_{r=j}^k r^{-1}\), \(h_{k+1}=0\). Under independent rate-\(b\) gaps, Minkowski gives \(\|A_j\|_p\le (p!)^{1/p}h_j/\rho\) for \(p=2,4\) since \(w_r\le m/r\). One has \(\sum_j h_j=k\) and \(\sum_j h_j^2=2k-\sum_{r=1}^k1/r\) by ordering the two indices in the double sum. Likewise \(\bar h_i=i^{-1}\sum_{j\le i}h_j=1+h_{i+1}\) and \(\sum_i\bar h_i^2\le5k\).

Conditional independence and gap domination now give \(\mathbb E_x\operatorname{Var}_x(Y\mid E)\le4k/\rho^2\). For the remaining variance, apply domination to the increasing envelope \(E_i(1+x\bar A_i)^2\). Cauchy–Schwarz under the product law bounds its expectation by \(\sqrt2 b^{-1}(1+24^{1/4}x\bar h_i/\rho)^2\). Since \(iw_i\le m\), the gap variance inequality and Euclidean triangle inequality give
\[
 \operatorname{Var}_x f
 \le \frac{\sqrt2 k}{\rho^2}\bigl(1+24^{1/4}\sqrt5\,x/\rho\bigr)^2 .
\]
Adding the two estimates gives the claimed constant because \(24^{1/4}\sqrt5<5\) and \(4+\sqrt2<6\). Finally the real part of the centered tilted characteristic function is at least \(1-(\Im u)^2\operatorname{Var}_x Y/2\), which is at least \(1/4\) at the stated width. Multiplication by the positive real normalizer and a unit complex phase recovers the physical transform.
