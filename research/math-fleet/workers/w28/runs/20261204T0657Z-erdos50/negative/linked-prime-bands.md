# Conditional prime counts across linked ranges

Let \(F\) denote the totient-ratio distribution and suppose \(F'(x)=d\in(0,\infty)\) at an interior point \(x\). Write \(h=Z^{-1}\), \(A_h=\{|X-x|\le h\}\), where \(X=\prod_p(1-1/p)^{B_p}\) with independent Bernoulli bits of mean \(1/p\). Put \(\theta=30/43\). Fix disjoint exponent intervals
\[
0<a_1<b_1<a_2<b_2<\cdots<a_k<b_k\le1,\qquad
a_i>\theta b_{i+1}\ (i<k),\qquad a_k>\theta .
\tag{1}
\]
Let \(N_i=\sum_{Z^{a_i}<p\le Z^{b_i}}B_p\) and \(\lambda_i=\log(b_i/a_i)>0\). For each fixed choice of integers \(m_i\ge1\), with \((n)_m=n(n-1)\cdots(n-m+1)\), one has the conditional factorial-moment limit
\[
\mathbb E\left[\prod_i(N_i)_{m_i}\mid A_h\right]
\longrightarrow \prod_i\lambda_i^{m_i}.
\tag{2}
\]
This controls the joint law on the event every indicated band contains a mark. The lowest exponent can be less than \(1/2\), or even arbitrarily small if sufficiently many links intervene. Equation (2) does not permit deleting an intermediate band with \(m_i=0\) when that removal breaks (1).

## Proof for localized tests

Use log coordinates \(Y=-\log X\), \(y=-\log x\), and jumps \(w(t)=\log(t/(t-1))\). The law \(\nu\) of \(Y\) has finite positive derivative \(g=xd\) in its distribution function at \(y\). We first prove the weighted assertion for a fixed compactly supported Lipschitz test \(f((Y-y)/h)\), with right-hand side before normalization \(hg\int f\,\prod_i\lambda_i^{m_i}+o(h)\).

Split each prime range into at most \(O(\log Z)\) disjoint dyadic intervals, intersected with the exponent range at their endpoints. Expand the factorial moments into ordered tuples of distinct primes, with \(s=\sum_i m_i\) labelled coordinates. For each tuple of dyadic intervals, order their scales as \(Q_1\le\cdots\le Q_s\), retaining their labels. Put \(Q_{s+1}=Z\). All \(Q_j\) are fixed positive powers of \(Z\) up to constant factors. By the strict inequalities in (1), for some fixed \(\epsilon>0\) and all sufficiently large \(Z\),
\[
H_j:=Q_j^2/Q_{j+1}\ge Q_j^{17/30+\epsilon}\quad(1\le j\le s).
\tag{3}
\]
For two coordinates from the same band use \(a_i>\theta b_i\), which follows from (1).

In a dyadic interval \(I_j\subset[Q_j,2Q_j]\), consider the discrete kernel on log displacements
\[
K_j=\sum_{p\in I_j}\frac{\delta_{c_j w(p)}}{p-1},
\]
where \(c_j\) is a fixed positive integer. The main term uses \(c_j=1\); doubled or merged jumps below need other bounded integers. Let \(K_j^*\) denote the pushforward of \(\mathbf1_{I_j}(t)\,dt/((t-1)\log t)\) under \(t\mapsto c_jw(t)\). Its density is \(t/(c_j\log t)\) on an interval of length \(O(1/Q_j)\). Its supremum and total variation, including endpoint jumps, are \(O(Q_j/\log Q_j)\), while its mass is \(O(1/\log Q_j)\). These constants allow all truncated dyadic intervals.

The Guth–Maynard prime number theorem in short intervals implies the following uniform discrepancy bound in \([Q_j,2Q_j]\). In every interval of length at most \(C H_j\), replacing prime counting by \(dt/\log t\) incurs error \(o(H_j/\log Q_j)\). For lengths at least \(Q_j^{17/30+\epsilon/2}\), apply the short-interval theorem uniformly, subdividing intervals longer than the corollary’s upper length bound into pieces of comparable length below that bound. Shorter intervals fit in an interval of that latter length and both contributions are \(o(H_j/\log Q_j)\). The bound also applies after restricting to any subinterval and is uniform in all boxes at fixed exponent ranges. [Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3](https://annals.math.princeton.edu/2026/203-2/p06).

The convolution of the continuous kernels at indices greater than \(j\) with the test at scale \(h\) is supported in an interval of length \(O(1/Q_{j+1})\), with total absolute integral \(O(h/\prod_{l>j}\log Q_l)\). Its supremum plus total variation is
\[
O\left(h Q_{j+1}/\prod_{l>j}\log Q_l\right).
\tag{4}
\]
For \(j=s\) this is the scaled original test. Otherwise apply the supremum and variation bounds for the density of \(K_{j+1}^*\), multiplying by the absolute integral of the remaining convolution. Reflections or translations do not change these bounds.

At a fixed previous displacement, the supporting interval for the variable \(t\in I_j\) has length \(O(Q_j^2/Q_{j+1})\), since \(|(c_jw)'(t)|\asymp Q_j^{-2}\). The additional weight \((t-1)^{-1}\) divides the supremum and variation bound (4) by \(O(Q_j)\), in the sense that both are \(O(hQ_{j+1}/(Q_j\prod_{l>j}\log Q_l))\). Partial summation with the preceding discrepancy estimate shows that replacing \(K_j\) by \(K_j^*\) makes an error supported in \([-C/Q_j,C/Q_j]\) with supremum
\[
o\left(hQ_j/\prod_{l\ge j}\log Q_l\right).
\tag{5}
\]
The argument uses arbitrary shifts of the supporting interval, so its bound is uniform in the value before the chosen jumps.

Propagate (5) through the still-discrete earlier indices. A function bounded by \(M\) on an interval of width \(O(1/Q_{l+1})\) has discrete convolution with \(K_l\) bounded by \(O(MQ_l/(Q_{l+1}\log Q_l))\) on an interval of width \(O(1/Q_l)\). This follows by the same interval-length restriction and a short-interval prime-count upper bound, and does not require differentiating the error. Applying this successively and integrating the resulting function against \(\nu\) at \(y\) incurs error \(o(h/\prod_{l=1}^s\log Q_l)\): finite upper local density gives \(\nu([y-C/Q_1,y+C/Q_1])=O(1/Q_1)\). Telescoping at all \(s\) stages replaces every discrete kernel by its continuous version with this same total error in each box.

The resulting continuous convolution has supremum plus variation \(O(hQ_1/\prod_l\log Q_l)\), supported within \(O(1/Q_1)\) of \(y\) when integrated against \(\nu\). The definition of the derivative at \(y\) and integration by parts replace \(\nu\) by \(g\) times Lebesgue measure, with a further uniform \(o(h/\prod_l\log Q_l)\) error. Its integral is exactly \(hg\int f\prod_j K_j^*(\mathbb R)\). Summing over the \(O((\log Z)^s)\) boxes preserves an \(o(h)\) total error. The continuous mass of each complete exponent interval tends to \(\lambda_i\).

It remains to justify using the kernels in the factorial moments. Delete all distinct selected primes in a tuple. This introduces the product of insertion odds \(\prod_j(p_j-1)^{-1}\), the shifted test at \(Y+\sum_jw(p_j)\), and factors \(\prod_j(1-B_{p_j})\) in its expectation. Dropping the last factors incurs an error bounded by the sum over marked coordinates \(j\) after using a nonnegative Lipschitz majorant for \(|f|\). Deleting that additional occurrence of \(p_j\) costs another odds factor \(O(Z^{-a_1})\) and doubles its displacement. The preceding kernel argument, valid for the doubled jump too, gives total error \(O(Z^{-a_1}h)\). Finally the product of unrestricted prime sums contains tuples with repeated entries within a band. For each coincidence pattern merge equal primes, retaining their multiplicities as \(c_j\) and bounding every extra odds factor by \(O(Z^{-a_1})\). Merging leaves at least one coordinate per band, so (3) still holds. There are finitely many coincidence patterns and their combined contribution is again \(O(Z^{-a_1}h)\).

Approximate the indicator of the log-coordinate version of \(A_h\) above and below by fixed compactly supported Lipschitz tests. Its rescaled endpoints tend to \(\pm1/x\), and the limiting test functional is absolutely continuous, giving (2) after division by \(\Pr(A_h)\sim 2dh\).

## Probability on configurations meeting every band

Under the conditional law given \(A_h\), weight configurations by \(\prod_i N_i\) and normalize to obtain a probability law. By (2), all factorial moments of \((N_i-1)_i\) in this weighted law converge to those of independent Poisson variables of means \(\lambda_i\), since \(n(n-1)_m=(n)_{m+1}\). The multivariate Poisson law is moment-determinate, and the bounded converging moments give tightness and uniform integrability at every fixed order. Consequently, for every fixed tuple \(n_i\ge1\),
\[
\Pr(N_i=n_i\ (1\le i\le k)\mid A_h)\to\prod_i e^{-\lambda_i}\lambda_i^{n_i}/n_i!.
\]
Inverting the weight by the bounded observable \(\prod_i1/N_i\) also gives the all-bands-occupied probability \(\prod_i(1-e^{-\lambda_i})\) in the limit. Inverting only a subset of factors yields corresponding mixed weighted limits on that event.

## Matching the two-prime upper bound at the same target width

Take the three exponent intervals
\[
I_1=(0.36,0.37),\qquad
I_2=(0.5-\delta,0.5-\delta/2),\qquad
I_3=(0.700,0.705)
\]
with a fixed sufficiently small \(\delta>0\). They satisfy (1). If \(c>0\) is the fixed power saving in the [two-prime curvature estimate](../positive/critical-two-prime-curvature.md) for its earlier-mark gap \(\epsilon=0.1\), decrease \(\delta\) so that \(P^{-c/2}\le hP^2\le 1\) for \(P\) in the second exponent band. All pairs of full dyadic shells \((T,2T]\), \((P,2P]\) inside the first two bands then satisfy \(P^{1/2+\epsilon}\le T\le P\). At the very same \(h=1/Z\), the curvature result bounds
\[
\mathbb E[\mathbf1_{A_h}N_{(T,2T]}N_{(P,2P]}]\ll h/\log^2P .
\tag{6}
\]

The linked calculation shows why this bound can coexist with a finite positive derivative. Even for each single pair of full dyadic shells, set \(u_T=\int_T^{2T}dt/((t-1)\log t)\asymp1/\log T\), and define \(u_P\) similarly. Write \(V=N_{(T,2T]}N_{(P,2P]}\) and let \(N_3\) cover the entire fixed third band. The per-box error in (5), after integration at \(y\), is little-o *relative* to \(hu_Tu_P\) after summing just the third-band boxes. The same argument with two coordinates from the third band gives, uniformly in the full first and second shells,
\[
\mathbb E[V N_3\mid A_h]=(1+o(1))u_Tu_P\lambda_3,\qquad
\mathbb E[V N_3^2\mid A_h]=(1+o(1))u_Tu_P(\lambda_3+\lambda_3^2).
\]
For deletion and coincidence errors with the first two bands held dyadic, the same fixed boxes remain or merge repeated coordinates in the third band. The extra inverse-power weight dominates the fixed number of logarithms. Passing from smooth tests to indicators in a relative estimate uses the same upper and lower Lipschitz approximations followed by their fixed transition widths tending to zero. Cauchy–Schwarz in the measure \(V\,d\Pr(\cdot\mid A_h)\) yields
\[
\mathbb E[V\mathbf1_{N_3>0}\mid A_h]\ge
 (1+o(1))u_Tu_P\frac{\lambda_3}{1+\lambda_3}.
\tag{7}
\]
Thus conditional on \(F'(x)>0\), the power of \(\log P\) in (6) is already sharp for each such dyadic pair, even with the extra requirement of a later mark. Summing over both earlier and critical exponents entails \(\asymp(\log Z)^2\) dyadic pairs, giving an upper bound \(O(h)\) and a lower bound \(\gg h\) for the same aggregate. The full-band weighted limit yields the sharper explicit comparison
\[
\liminf_{Z\to\infty}
\frac{\mathbb E[\mathbf1_{A_h}N_1N_2]}{\Pr(A_h)}\ \ge\ 
\lim_{Z\to\infty}\mathbb E[N_1N_2\mathbf1_{N_3>0}\mid A_h]
=\lambda_1\lambda_2(1-e^{-\lambda_3})>0 .
\tag{8}
\]
The equality follows by inverting only the third factor in the size-biased law.

For these fixed bands an upper bound \(o(h)\) for the aggregate along any sequence \(Z\to\infty\) would contradict a positive tangent. A strict deficit below \(\lambda_1\lambda_2(1-e^{-\lambda_3})\) after normalization by \(\Pr(A_h)\) would also suffice. Merely changing the bounded cutoff parameter, integrating (6) over a continuum of \(P\), or obtaining a third ordinary prime-density factor after adding a third summation does not give such a deficit. Proving an averaged saving using the arithmetic of actual precursor ratios remains an open step here.

A connected chain of even two consecutive marks ending at the finest width necessarily has product exponent exceeding \(\theta+\theta^2>1\). Thus this smoothing procedure also cannot force a product below \(Z\) in conflict with the rational denominator bound.
