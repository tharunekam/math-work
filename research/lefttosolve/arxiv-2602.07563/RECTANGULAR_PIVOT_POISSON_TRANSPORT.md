# Exact Poisson-clock transport at the rectangular interior pivot

Let \(a=m-k>0,\ b=n-k>0,\ R=mn/k,\ z_*=m+n-k=a+b+k\). At this physical mark the normalized argument is \(u_*=z_*/R=1-(1-k/m)(1-k/n)\); for \(2k\)-by-\(2k\) boards this is \(3/4\). Let \(T_1,\ldots,T_k\) be the first \(k\) arrivals of a rate-\(b\) Poisson process, \(T_0=0\) and \(N(v)=\#\{j:T_j\le v\}\). Then the literal transform satisfies
\[
 F(z_*+w)=\frac{(b+1)^{\overline k}}{b^k}\,
 \mathbb E\prod_{i=1}^k\left[
  e^{-T_i}+(z_*+w)\int_0^{T_i}\frac{e^{-v}}{a+N(v)}
                  \exp\left(w\int_v^{T_i}\frac{dh}{a+N(h)}\right)dv\right]. \tag{1}
\]
The clocks have no dependence on \(w\). The expectation converges absolutely when \(\Re w<ab/k\), and rational continuation gives the same transform wherever regular. For the convergence assertion, absolute values bound the positive-\(\Re w\) exponent by \((\Re w)_+\sum_i T_i/a\le (\Re w)_+ kT_k/a\); the remaining prefactors grow at most polynomially in \(T_k\), which has a gamma tail at rate \(b\). In this half-plane \(\Re(z_*+w)<R\), precisely the integrability abscissa. This formula by itself does not prove a zero-free disk about the pivot.

## The cancellation at every U event

Start with the exact physical reverse count \(Z_{s,d}\), \(F=H_0 Z_{k,k}\), from REVERSE_COUNT_PROCESS.md. Write \(s\) for remaining U labels and \(d\) for remaining U labels still carrying a live V. Its diagonal \(D_{s,d}\), U numerator \(\lambda_s\), and V coefficient in units of \(d\) obey
\[
 mD_{s,d}=(m-d)(b+s)-(s-d)(z_*+w)
          =(m-s)(b+d)-(s-d)w,\qquad
 m\lambda_s=(m-s)b-sw,\qquad mv=z_*+w .
\]
The \(\lambda_s\) branches choose a remaining label uniformly. Divide by \((m-s)/m\) and represent holding times by the rate \(b+d\). The U events then have basic constant rate \(b\), the independent V expiries have unit rate, and the complete U event at stage \(s\) gets multiplier \(1-ws/[b(m-s)]\). Each V expiry while its U is live gets multiplier \((z_*+w)/(m-s)\). The continuous reward is \(w(s-d)/(m-s)\). We may run the process until all U labels have left, even after \(d=0\), since the same recurrence with no live V gives normalized value one at \(d=0\).

Every U stage \(s=1,\ldots,k\) occurs once. The product of all its jump multipliers cancels exactly against the \(w\)-dependent factors in \(H_0\); the remaining constant is \(\prod_{s=1}^k(b+s)/b=(b+1)^{\overline k}/b^k\). Order the independent unit V lifetimes according to the independent uniform U expiry permutation. For label \(i\), if its V lifetime exceeds \(T_i\) it pays no price. Otherwise it expires at \(v<T_i\) with density \(e^{-v}\), pays \((z_*+w)/(a+N(v))\) there, and contributes continuously from \(v\) to \(T_i\). Given the U times the V integrals factor, giving (1). The event expansion may first be justified at small real \(w\) where all pivots are strictly positive; absolute convergence and continuation prove the stated range.

## Real pivot and independent gap form

At \(w=0\), put \(P_j=e^{-T_j}-e^{-T_{j+1}}\) for \(0\le j<k\). These are the first \(k\) ordered stick-breaking weights with independent fractions \(\mathrm{Beta}(1,b)\), since \(e^{-(T_{j+1}-T_j)}\sim\mathrm{Beta}(b,1)\) independently. Equation (1) reduces to
\[
 F(z_*)=\frac{(b+1)^{\overline k}}{b^k}\,
  \mathbb E\prod_{i=1}^k\left[1+\sum_{j<i}\frac{n-j}{a+j}P_j\right]. \tag{2}
\]
At \(z=0\), (1) reduces to the independently verified normalization \(F(0)=1\).

There is also a scalar affine recursion. Factor \(e^{-T_i}\) out of each bracket in (1); the joint tilt by \(\exp(-\sum_i T_i)\), together with its initial prefactor, changes the gap after \(j\) expiries into an independent \(\mathrm{Exp}(n-j)\) variable \(X_j\). Write \(Y_i\) for the residual factor, \(Y_0=1\). Direct integration of one gap yields
\[
 Y_{j+1}+c_j=(Y_j+c_j)\exp(v_j X_j),\qquad
 v_j=1+\frac w{a+j},\quad
 c_j=\frac{n-j}{a+j+w},\qquad F(z_*+w)=\mathbb E\prod_{i=1}^k Y_i .
\]
At a denominator zero in \(c_j\) take the continuous limit of
\(Y_j e^{v_jX_j}+c_j(e^{v_jX_j}-1)\).
At the real pivot the \(i\)-th bracket of (1) is an increasing concave function of the original gaps: its expression in (2) equals a positive constant minus a positive combination of the \(e^{-T_j}\), by summation by parts since \((n-j)/(a+j)\) decreases with \(j\). The induced pivot tilt of the independent gap density is therefore log-concave.

The exact companion check_pivot_poisson.py, blob 7e2dda1cd7f7d79914b169635480656712d3f6cd, expands each bracket of (1) into its independent-gap exponentials and integrates them symbolically in \(w\). It recovers the rational function from the original physical backward event flow independently on \((k,a,b)=(2,1,3),(2,2,2),(3,1,2),(3,3,3),(3,2,4)\), in every case including \(F(0)=1\). The full neighborhood theorem at the fixed \(2k\)-by-\(2k\) pivot is proved separately in DENSE_INTERIOR_CONNECTED_TUBE.md by conditional contraction and scalar saddle analysis.
