# Invariant escape mass in the positive variation of the cubic price

Let \(a_1<a_2<\cdots\) be an integer \(B_3\) sequence with \(a_i\le D i^3\).
Write \(b_i=a_i/i^3\), \(d_i=(a_{i+1}-a_i)/i^2\), and
\(v_i=i(b_{i+1}-b_i)\). The exact relation between normalized gaps and
the logarithmic slope of the price is
\[
 0\le d_i-v_i=a_{i+1}\!\left(\frac1{i^2}-\frac{i}{(i+1)^3}\right)
 \le D(3+3/i+1/i^2)\le7D. \tag{1}
\]
In particular the price normalization changes the slope by a bounded
amount even when the individual gap is macroscopic.

Let \(M<N\), \(W=\log(N/M)\), with \(W\to\infty\) along any sequence of
moving intervals. The cube-window argument of
[MovingGapTailMass.md](MovingGapTailMass.md), commit
`44e5892994e32e3c2811894071fa96b3ec6344e7`, gives for every *fixed*
\(K\) the global gap-tail estimate
\[
 \liminf \frac1W\sum_{\substack{M\le i<N\\d_i>K}}\frac{d_i}{i}
 \ge \kappa,\qquad
 \kappa=\frac1{486\cdot168\cdot246\log64}. \tag{2}
\]
The one-based index \(i\) here corresponds to \(j+1\) there. Shifting
both endpoints by one, and deleting a fixed initial term if necessary,
changes logarithmic widths by \(O(1)\).

For any real sequence \(y_i\) with \(i(y_{i+1}-y_i)\le L\) and every
fixed \(B\ge0\), the same absolute \(\kappa\) satisfies
\[
 \liminf\frac1W\sum_{M\le i<N}
 \left[(b_{i+1}-y_{i+1})-(b_i-y_i)-B/i\right]_+\ge\kappa. \tag{3}
\]
This strengthens the slope-dependent variation bound in
[NormalizedPriceVariation.md](NormalizedPriceVariation.md). The lower
bound in (3) is independent of \(D,L,B\); each of these is held fixed
in taking the limit. Indeed put \(s_i=i(y_{i+1}-y_i)\). For \(0<\epsilon<1\),
if \(d_i>K\) with \(K>(7D+\max(0,L)+B)/\epsilon\), then
\(v_i-s_i-B\ge(1-\epsilon)d_i\). Apply (2), then let \(\epsilon\downarrow0\).

## Equality of the atoms at infinity

For a nonnegative observable \(x_i\), let
\[
 \mathcal M_{M,N}(x)=\frac1W\sum_{M\le i<N}\frac{x_i}{i}\,\delta_{x_i}
\]
on the one-point compactification \([0,\infty]\).
Assume now \(|s_i|\le L\). In any paired weak limit
\((\chi,\psi)\) of \((\mathcal M(d),\mathcal M((v-s)_+))\) one has
\[
 \chi(\{\infty\})=\psi(\{\infty\})\ge\kappa. \tag{4}
\]
The equality also holds with any fixed nonnegative amount subtracted
from \(v_i-s_i\) before taking its positive part.

For uniform boundedness, a dyadic block \(m\le i<2m\) satisfies
\(\sum d_i/i\le(a_{2m}-a_m)/m^3\le8D\). Every interval of width \(W\)
meets at most \(2+W/\log2\) dyadic blocks. The other total masses are
also uniformly bounded, since \(x_i=d_i\) and \(z_i=(v_i-s_i)_+\)
differ by at most \(C=7D+L\). To prove the general escape invariance
for such a bounded perturbation of nonnegative observables, let \(f_K\)
be zero on \([0,K]\), linear from zero to one on \([K,2K]\), and one
on \([2K,\infty]\). Then
\[
 |x f_K(x)-z f_K(z)|
 \le C{\bf1}_{\{\max(x,z)\ge K\}}+(C/K)\min(x,z)
 \le (2C/K)(x+z).
\]
Taking the weighted sum and then passing to the paired weak limit makes
the difference of the two \(f_K\) integrals \(O(1/K)\). As \(K\to\infty\),
bounded convergence leaves precisely the difference of the atoms at
infinity. By (2), the \(f_K\) integral against \(\chi\) is at least
\(\kappa\) for each \(K\), since \(f_K=1\) above \(2K\).
This proves (4).

## A positive fraction of individual dyadic variation profiles

For \(m=2^r\), let
\(\rho_r=\sum_{m\le i<2m}(d_i/i)\,\delta_{d_i}\) and
\(\pi_r=\sum_{m\le i<2m}((v_i-s_i)_+/i)\,\delta_{(v_i-s_i)_+}\).
Every paired subsequential weak limit of individual dyadic profiles has
equal atoms at infinity, by the same ramp-function bound and the uniform
one-block mass bounds. Now let \(\Lambda\) be any weak limit of empirical
probability laws of \((\rho_r,\pi_r)\) along consecutive intervals of
rank exponents whose lengths tend to infinity. Its barycentres are
\(\log2\) times paired moving-interval limits of the previous measures.
Testing with \(f_K\) and taking \(K\to\infty\) shows
\[
 \mathbb E_\Lambda[\rho(\{\infty\})]=
 \mathbb E_\Lambda[\pi(\{\infty\})]\ge(\log2)\kappa .
\]
Equality of the escape masses holds almost surely here, since the
paired-profile compact limits have this equality and the deterministic
ramp estimate is uniform. As \(\rho\) has mass at most \(8D\), with
probability at least \((\log2)\kappa/(16D)\) the common atom at infinity
has size at least \((\log2)\kappa/2\). This forced positive share of
price variation persists after every fixed two-sided logarithmically
Lipschitz correction. The positive-frequency statement here uses the
full dyadic population; the separate individual good-profile estimates
are given in [IndividualGapProfileLaws.md](IndividualGapProfileLaws.md).

## Corrections with unbounded logarithmic slope

The bounded-slope argument also quantifies the amount of concentrated
positive slope a correction must supply in order to erase the escape
from (4). Let \(s_i=i(y_{i+1}-y_i)\) have bounded first absolute moments
on the moving intervals under consideration:
\(\sup W^{-1}\sum |s_i|/i<\infty\). In any joint subsequential weak limit
of the weighted slope measures, let \(e(x)\) denote the mass at infinity
of the limit measure for a nonnegative observable \(x\). Then
\[
 e(d)-e(s_+)\ \le\ e((v-s)_+)\ \le\ e(d)+e(s_-),
 \qquad s_-=\max(-s,0). \tag{6}
\]
In particular any correction with uniformly integrable absolute logarithmic
slope preserves all the positive escape mass, even when its slope is
unbounded. Uniform integrability of the positive part alone suffices for
the lower bound \(e((v-s)_+)\ge e(d)\). A correction which eliminates the
escape must itself have at least \(\kappa\) mass in concentration of its
positive slope.

For the proof, put \(s_i^T=\max(-T,\min(T,s_i))\),
\(w_i^T=(v_i-s_i^T)_+\), and \(z_i=(v_i-s_i)_+\). For every \(K\ge0\),
the monotone one-Lipschitz function \(u\mapsto(u-K)_+\) gives
\[
 -(s_i-T)_+
 \le (z_i-K)_+-(w_i^T-K)_+
 \le (-s_i-T)_+ .
\]
The weighted quantity \(W^{-1}\sum(x_i-K)_+/i\) is exactly the integral
against \(\mathcal M(x)\) of the continuous function
\(u\mapsto(1-K/u)_+\), extended by zero at \(0\) for \(K>0\) and by one
at infinity. Thus it converges along a weakly convergent subsequence.
For the bounded corrections \(s^T\), pass if necessary to a diagonal
further subsequence for the positive integer cutoffs \(T\); by (4) every
\(w^T\) has escape \(e(d)\). Take limits of the displayed finite
inequalities, first in the interval sequence, then \(K\to\infty\), and
finally \(T\to\infty\). Bounded convergence for the continuous cutoff
functions gives (6) with coefficient one on both sides. This argument is
valid separately for each jointly chosen weak limit.

## Pinned moving-interval inputs

For the capped transfer on every sufficiently wide moving rank interval, [MovingRankGap.lean](https://github.com/tharunekam/math-work/blob/66444ad695bcab33f8650fd1da1f8680c8d22238/research/lefttosolve/Erdos41.erdos_41/MovingRankGap.lean) supplies independently kernel-checked finite arithmetic. The later [UniformMovingRankTail.lean](https://github.com/tharunekam/math-work/blob/17a3172d61bb49ed4dfdc135a51bb492c7762a96/research/lefttosolve/Erdos41.erdos_41/UniformMovingRankTail.lean) proves a positive first-moment tail and divergent square mean on every sequence of intervals of diverging logarithmic width for arbitrary increasing B₃ rows. In particular, the proof of (3) can invoke that cap-free gap input and use the cubic cap solely in the elementary comparison (1). The explicit constant from the cap-free proof is 1/(486·6612480·log 2); the sharper capped paper constant in (2) remains as stated.
