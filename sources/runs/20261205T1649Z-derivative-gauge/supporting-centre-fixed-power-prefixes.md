# All fixed-power prime prefixes at true lower supporting centres

For the ordinary Euler law \(X=\prod_p(1-1/p)^{B_p}\), let \(R_P=\prod_{p\le P}(1-1/p)^{B_p}\), with independent bits of means \(1/p\), and let \(F\) be the CDF of \(X\). Fix a compact \(J\subset(0,1)\). Suppose \(x\in J,\ d>0\), and \(F(z)-dz\) has a local minimum at \(x\). For every fixed \(t>0\) there exists \(c_{J,t}>0\) such that for every bounded interval \(I\) of positive length,
\[
   \liminf_{H\to\infty} H\Pr(R_{H^t}\in x+H^{-1}I)\ \ge\ c_{J,t}d|I|. \tag{1}
\]
There are such nonattained supporting centres in every interior open interval and for every \(d>0\), as proved in [the affine-tangent note](affine-subsequential-tangents.md), blob c33108fae473d2adbbe175281f9006035230089f. Hence vanishing on any single positive-power prefix and signed window cannot be established at every potential centre by a universal arithmetic argument; there are actual centres satisfying all the lower bounds, irrespective of whether their full derivatives exist.

## Coarse information for a changing finite prefix

Put \(h=H^{-1},\ m=\min(t/2,1/2),\ \delta=m/10000,\ B=m+4\delta<t\), and \(A(s)=\Pr(x<X\le x+s)\). The supporting inequalities are \(A(s)\ge ds\) and \(\Pr(x-s\le X\le x)\le ds\) for all small \(s>0\). Equation (2) of the affine-tangent note gives
\[
              \int_{1/R}^{s_0} A(s){ds\over s^2}\ll_J d\log R
\]
for all sufficiently large \(R\), with a fixed small \(s_0>0\). The threshold can depend on \(x,d\).

Let \(A_H(s)=\Pr(x<R_{H^t}\le x+s)\). The log-tail \(T=\sum_{p>H^t}B_p\log(p/(p-1))\) satisfies \(\mathbb E e^{H^t T}=O(1)\), since \(H^t w_p=O(1)\) and \(H^t\sum_{p>H^t}p^{-2}=O(1)\). Except on a set of mass \(O(\exp[-H^{(t-B)/2}])\), one has \(0\le R_{H^t}-X\le T\le z_H=H^{-(t+B)/2}\). Thus uniformly for \(H^{-B}\le s\le s_0\),
\[
  A_H(s)\ge A(s-z_H)-O(e^{-H^{(t-B)/2}}),\qquad
  A_H(s)\le A(s)+d z_H+O(e^{-H^{(t-B)/2}}).
\]
The upper bound also holds for the possible atom \(\Pr(R_{H^t}=x)\) with \(A(s)\) omitted when \(s=0\). It follows that \(A_H(s)\ge(1-o(1))ds\) on the range, after reducing \(s_0\) to a supporting neighbourhood. Both \(\int_{H^{-B}}^{s_0} A_H(s)ds/s^2\) and \(\int_{(H^{-B},s_0]}s^{-1}dA_H(s)\) are \(O_J(d\log H)\). For the second use Stieltjes integration by parts and drop the negative lower-end term. The ordinates used next can be selected off the finite prefix's atoms.

Choose \(b\in[m,m+\delta]\) with \(A_H(l)/l=O_{J,t}(d)\), \(l=H^{-b}\), by the first averaged bound. Among disjoint factor-10 slabs contained in \([H^{-(b-\delta)},H^{-(b-2\delta)}]\) choose one with \(\int_{[v,10v]}s^{-1}dA_H(s)=O_{J,t}(d)\), using the second bound and \(\gg_t\log H\) slabs. Their endpoints may be perturbed to avoid atoms, still with this number of slabs. Write \(v=H^{-a}\). Endpoint selection and integration by parts give
\[
       \int_{(l,v]}s^{-1}dA_H(s)\ge(1-o(1))d(b-a)\log H-O_{J,t}(d).
                                                                            \tag{2}
\]

## A positive small-scale prime kernel

For \(l<s\le v\) the source prefix has value \(x+s\). Put \(Q=1/\log(1+s/x)\), so the desired sum of inserted log-jumps, multiplied by \(Q\), is \(1+O_{J,I}(Qh)\), in an interval of length \((1+o(1))|I|Qh/x\). Use one prime on a smooth subinterval of \([.9Q,1.1Q]\), with a fixed nonnegative cutoff positive near \(Q\). Reserve \([m+2\delta,m+3\delta]\) in prime exponents for \(k-1\) larger labels. Partition it into \(k-1\) disjoint subintervals of equal length and choose in each any complete dyad \([Q_i,2Q_i]\), with one fixed smooth nonnegative interior cutoff, bounded by 1. All dyad odds masses are \(\asymp_t1/\log H\). The cutoffs can also be chosen bounded by 1 on the minimum dyad.

Here are explicit choices for the Fourier threshold. Set \(u_0=m-3\delta,\ u_1=m+5\delta\); all scales, including \(Q\), lie in \([H^{u_0},H^{u_1}]\) eventually. Put
\[
 \Delta={5u_0/4-u_1\over2u_1}>0,\quad A_0=6/u_0,\quad
 K=\lceil4A_0\rceil+4,\quad
 \eta={1\over4}\min\{\Delta/4,1/16,1/[8(2^K-2)]\},\quad
 k=\lceil6/(u_0\eta)\rceil .
\]
The prime-odds estimate used is (1) of [the dyadic exponential-sum proof](prime-reciprocal-exponential-sum.md), blob dd2b2ed4f7f419a5b65dfd67475ddfdcd7ae49c5. It gives normalized Fourier decay \(O(Q_i^{-\eta})\) for frequencies \(Q_i^\Delta\le|\zeta|\le Q_i^{A_0}\), uniformly over incomplete dyads, hence for the fixed smooth cutoffs by partial summation. The proof uses Vaughan's identity and the classical derivative test; no unproved hypothesis on primes is used. The low-pass estimate for the minimum dyad is derived in §“Microscale smoothing inside a tuple” of [the high-factorial note](high-factorial-all-cutoff-tangents.md), blob 1b09e62209c674bfbd3019893be300f780a38d05. Both source blobs and the affine-tangent note are pinned by commit f522df18e4e48e35184bed6fca3bee823bf9a710 in the same run directory. Only the arithmetic kernel from the high-factorial note is used, without its full-derivative hypothesis.

For clarity, normalize each smooth dyad law to a probability in the coordinate \(Qw_p\). At \(V=Q^{1/4}\) the minimum law smoothed with \(V K_0(V\cdot)\) differs uniformly by \(o(1)\) from its continuous dyad density, with \(K_0\) a fixed Schwartz kernel having compactly supported Fourier transform equal to 1 near \([-1,1]\). This follows by the uniform PNT on inverse intervals of length \(Q^{3/4+o(1)}\). That density is uniformly bounded below near 1 and is uniformly Lipschitz. The other \(k-1\) jumps together are \(o(1)\) deterministically because their minimum exponent exceeds \(b\) by at least \(\delta\). Thus the smoothed tuple density is bounded below near 1.

Test the target with a smooth nonnegative bump of unit integral and width comparable to \(|I|Qh/x\) supported inside the target window. Replacing the coarse smoothing by this fine test preserves the lower density up to \(o(1)\): at \(V\le|\xi|\le H^4\) the normalized frequency for block \(i\) is \(|\xi|Q/Q_i\in[Q_i^\Delta,Q_i^{A_0}]\) by the strict margins above. The product of transforms is \(O_{t,k}(H^{-k u_0\eta})\), overcoming the length \(O(H^4)\). Beyond \(H^4\) the bump's Schwartz transform has integral \(o(1)\), as its width is at least a fixed \(I,J\)-dependent multiple of \(H^{-1}\). Equivalently one may convolve the coarse density also with the fine unit bump and estimate the difference by Fourier inversion. Multiplying back by the bump width and fixed supremum constant therefore gives hit probability \(\gg_J |I|Qh\) for every choice of the larger dyads and each source ordinate. Each of the \(k-1\) exponent subintervals contains \(\gg (\delta/k)\log H\) disjoint complete dyads. Undo the odds normalization and sum over their independent choices. The total insertion odds are at least
\[
      c_{J,t}'\,{|I| h\over s\log H}.                                  \tag{3}
\]
For fixed \(t\) the constant is strictly positive; the dyad summation contributes a factor bounded below by \((c_1\delta/k)^{k-1}\) for an absolute cutoff-dependent \(c_1>0\). No uniformity as \(t\downarrow0\) is asserted.

## Unique recovery and the bad-source estimate

Retain only source configurations with no occupied prime in \([x/(3s),2H^B]\). For large \(H\), every proposed label is in this interval, the minimum label lies below the other labels, and all are below \(H^t\). In any destination the added tuple is exactly the \(k\) largest occupied primes at most \(2H^B\). Erasing them recovers the source, which determines \(Q\). The larger dyads are disjoint choices within their disjoint exponent subintervals. Product probabilities change by the product of insertion odds. Thus (3) may be integrated over all retained sources without multiple counting.

For the weight removed, clear a prohibited occupied prime \(q\) and set \(s'=(x+s)/(1-1/q)-x\). Then \(s\le s'\le10s\) and \(q\ge x/(3s')\). The deletion identity in the finite prefix and Mertens give, uniformly,
\[
 B_{\rm bad}\le10(\log(B/a)+o(1))\int_{[l,10v]}s^{-1}\,dA_H(s)
            \le {1\over4}\int_{[l,10v]}s^{-1}\,dA_H(s).
\]
The last constant follows from \(B=m+4\delta,\ a\ge m-2\delta,\ \delta=m/10000\). The upper edge contributes only \(O_{J,t}(d)\) by its selection. Combining (2)–(3) and the error bound proves (1), with a constant proportional to \(c'_{J,t}\delta\).

No claim about matching upper and lower limits follows. In particular, (1) holds simultaneously for all fixed powers at these true supporting centres, but does not prove differentiability at any of them.
