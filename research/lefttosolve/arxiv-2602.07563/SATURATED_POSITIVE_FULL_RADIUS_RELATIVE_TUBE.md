# Relative zero-free tube for every saturated rectangle

On an independent rate-one exponential board with short side \(k\) and long side \(m\), put \(Y=m C_{k,m,k}\). At every physical tilt \(0\le x<1\),
\[
 \operatorname{Var}_x Y\le 380k/(1-x)^2,\qquad
  \mathbb E e^{(x+it)Y}\ne0\quad\text{for } |t|\le (1-x)/(14\sqrt{k}).
\]

## The physical law

Use the [optimal-edge interval representation](grounded-ferrers-optimal-edge-law.md), with the short side saturated so the final stage runs to extinction. In hazard time the successive interbirth gaps have rates \(k-i\) at stages \(1\le i<k\). Each tag has an independent rate-one lifetime and earns physical reward \(w_i=m/(m-k+i)\) per unit hazard time while active in stage \(i\). The gap before the first birth earns zero reward and integrates out. The \(w_i\) decrease to one.

Reverse the gap indices. Let \(E_l\sim\mathrm{Exp}(l)\), \(1\le l<k\), and let \(H_j\sim\mathrm{Exp}(1)\), \(0\le j<k\), all independent. The tag born in stage \(k-j\) has lifetime \(H_j\). Define \(d_l=l/(m-l)\), \(d_0=0\), \(c_l=(m-k)l/(m-l)\), and \(G_{rj}=\sum_{l=r}^j E_l\). Then \(Y\) has law \(B-L\), where
\[
 B=\sum_{l<k}lE_l+\sum_{0\le j<k}H_j,\qquad
 L=\sum_{l<k}c_l E_l+\sum_{1\le r\le j<k}(d_r-d_{r-1})(G_{rj}-H_j)_+.
\]
Gap sums start at one. Indeed the reward of tag \(j\) is its entire lifetime plus \(\sum_{r\le j}(d_r-d_{r-1})\min(H_j,G_{rj})\). Expanding the minima gives the formula since \(c_l+(k-l)d_l=l\). After scaling all variables by \(1-x\),
\[
 F(x)=(1-x)^{-(2k-1)}\mathbb E e^{-\theta L},\qquad \theta=x/(1-x).
\]
All variables in \(L\) are homogeneous of degree one and \(H_0\) integrates out of the final expectation.

## Variance under the complementary tilt

Use the two proved square estimates and their proofs in [the macroscopic tube](SQUARE_POSITIVE_MACROSCOPIC_VARIANCE_TUBE.md) and [the relative tube](SQUARE_POSITIVE_FULL_RADIUS_RELATIVE_TUBE.md). The following substitutions verify the uniformity at every \(m\ge k\).

The added term \(\sum c_l E_l\) is linear, nonnegative and nondecreasing. The gap marginal potential \(V=-\log\mathbb E_H e^{-\theta L}\) remains convex and nondecreasing in each coordinate. Expectations of increasing nonnegative gap observables are dominated by their original independent expectations. For \(A_j=\sum_{l\le j}d_lE_l\), the conditional variance of \(L\) is bounded by \(\sum_j A_j^2\). Set \(\bar A_i=(k-i)^{-1}\sum_{j\ge i}A_j\). Differentiation of the conditional mean gives the bound \(c_i+(k-i)d_i(1+\theta\bar A_i)\le i(1+\theta\bar A_i)\) in coordinate \(i\). The harmonic majorants in the macroscopic estimate still apply since \(d_l/l=1/(m-l)\le1/(k-l)\). Hence the same log-coordinate Brascamp–Lieb estimate and square sums give \(\operatorname{Var}_\theta L\le (14+160\theta^2)k\).

For \(\theta>0\) let \(B'=B-H_0\). Homogeneity in the remaining \(2k-2\) coordinates gives \(\operatorname{Var}_\theta(B'+\theta L)=2k-2\). The conditional log-density derivative of age \(h\) for tag \(j\) is \(-1+s(h)\), where \(s(h)=\theta\sum_{r\le j}(d_r-d_{r-1}){\bf1}_{h<G_{rj}}\). The score in gap coordinate \(i\le j\) for the age-dependent penalty is the same clipped function \(\min(s,\theta d_i)\) as in the square proof. The clipped-score covariance bound therefore still gives
\(0\le\partial_i\mathbb E_\theta[B'\mid E]\le i+V_i\), since \(V_i\) includes the extra nonnegative term \(\theta c_i\). The refined log-coordinate Brascamp–Lieb inequality and integration by parts give variance at most \(k-1\) for this conditional mean.

For smoothing the marginal on all real gap vectors the added affine term can be negative outside the positive orthant. On the orthant the mollified potential with coordinate smoothing radius \(\varepsilon\) is bounded below by \(-\theta\varepsilon\sum_i c_i\). This gives the same dominated-convergence argument for the Brascamp–Lieb estimate at each fixed board and tilt.

For each tag put \(a=\sum_{r\le j:\theta d_r\ge2} E_r\) and \(b=\sum_{r\le j:\theta d_r>1/2}E_r\). A sum with no terms is zero. On \(0<h<a\) the log-density derivative is at least one and on \(h>b\) it is at most \(-1/2\). The conditional tail integrations of the square proof bound \(\operatorname{Var}(H_j\mid E)\le2(b-a)^2+20\). Every contributing index of \(b-a\) is between \(m/(1+2\theta)\) and \(2m/(2+\theta)\). The endpoint ratio is at most four, even after restriction to indices through \(j\). Thus its independent-gap \(L^2\) norm is at most \(\sqrt2(1+\log4)\). Gap domination bounds its tilted second moment by the same squared constant. Conditional independence yields \(\operatorname{Var}_\theta B'\le45k\). The triangle inequality now gives \(\operatorname{Var}_\theta(\theta L)\le68k\).

Twice differentiating the exact physical transform gives
\((1-x)^2\operatorname{Var}_xY\le 2k+\operatorname{Var}_\theta L/(1-x)^2\).
Use the first estimate for \(0\le x\le3/7\), and the estimate on \(\theta L\) for \(3/7\le x<1\), as in the square proof. Both yield the stated bound. The centered tilted characteristic function has real part at least \(1-t^2\operatorname{Var}_x Y/2\), strictly positive at the indicated endpoints. For rank one the normalized cost has the rate-one exponential law.
