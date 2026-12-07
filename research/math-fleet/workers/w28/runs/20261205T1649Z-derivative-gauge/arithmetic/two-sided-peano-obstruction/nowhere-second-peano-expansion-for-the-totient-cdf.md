# The Schoenberg totient CDF has no second-order Peano expansion at any interior point

Let \(F\) be the limiting CDF of \(\varphi(n)/n\), equivalently the law of \(R=\prod_p(1-1/p)^{B_p}\) for independent ordinary \(\Pr(B_p=1)=1/p\). For fixed \(0<x<1\) and any fixed nonnegative integer \(k\), let
\[
 E_k(x,r)=\inf_{\deg P\le k}\sup_{|t-x|\le r}|F(t)-P(t)|.
\]
For every \(\epsilon>0\), at every sufficiently small \(r>0\) one has \(E_k(x,r)\ge r^{187/61+\epsilon}\). There is also a sequence \(r_j\downarrow0\), independent of \(k\), with
\[
                     E_k(x,r_j)\ \ge\ r_j^{119/61+\epsilon}            \tag{1}
\]
for all sufficiently large \(j\). Since \(119/61<2\), no interior \(x\) admits an expansion \(F(x+t)=F(x)+d t+e t^2+o(t^2)\) with finite real coefficients. This is an unconditional statement about the original CDF, including points at which its first derivative vanishes. A finite strictly positive first derivative by itself gives only \(o(r)\) error and remains open.

## Two distinct primes at a freely chosen real target

For a partial squarefree prefix with current ratio \(y=R_v>x\), write \(T=y/(y-x)\). For a newly inserted prime \(p>T\), the next ratio is \(y(1-1/p)>x\), and its new ideal value is exactly
\[
                 Z=T+\frac{T(T-1)}{p-T}.
\]
For all sufficiently large real \(T\) we can choose primes \(p,q\) with
\[
 T+T^{4/7}\le p\le T+2T^{4/7},\quad
 Z+1\le q\le Z+O(X^{3/7}),\qquad X=T^{10/7}.
\]
Indeed there are \(\gg T^{4/7}/\log T\) choices of \(p\) in the first interval by Guth--Maynard, *New large value estimates for Dirichlet polynomials*, Annals of Mathematics 203 (2026), 623--675, Corollary 1.3. The exponent \(4/7\) exceeds \(17/30\) by \(1/210\), so the theorem applies at the shifted lower endpoint with any smaller fixed margin and the interval length is below its \(0.99\) cutoff. The candidate values of \(Z+1\) lie in \([cX,CX]\); different ones are spaced by \(\gg T^{6/7}=X^{3/5}\), using the exact reciprocal difference and the integer spacing of \(p\).

Use the unconditional mean-square prime gap estimate
\[
      \sum_{p_i\le C'X}(p_{i+1}-p_i)^2\ll_\delta X^{5/4+\delta}
\]
for each fixed \(\delta>0\), e.g. J. Maynard, *On the difference between consecutive primes*, arXiv:1201.1787v3, Theorem 3.1; the estimate of J. Stadlmann, *On the mean square gap between primes*, arXiv:2212.10867, is stronger than needed. If a candidate \(Z+1\) is followed by no prime at distance at most \(X^{3/7}\) (equality at its left endpoint allowed), it belongs to a gap of length \(g\ge X^{3/7}\). A gap contains \(O(1+g/X^{3/5})\) separated candidates. Summing the estimate first for the number of large gaps and then for their total length bounds the rejected choices by
\[
       O_\delta(X^{5/4-6/7+\delta}
                  +X^{5/4-3/7-3/5+\delta}).
\]
Both exponents before \(\delta\) are strictly smaller than \(2/5\) (their margins are \(1/140\) and \(5/28\), respectively). Taking, for example, \(\delta=1/500\), at least one of the \(\gg X^{2/5}/\log X\) choices survives. The harmless shift by one ensures \(q>Z\), including when \(Z\) itself is prime. The least prime at or after the shifted target works. The first possible crossing gap starts below \(C'X\) for a suitable fixed \(C'\).

The next ideal after adding \(q\) is \(T_{\rm new}=Z+Z(Z-1)/(q-Z)\gg X^{11/7}=T^{110/49}\). Also \(\log(pq)\le(17/7)\log T+O(1)\), and \(\log Z=(10/7)\log T+O(1)\). Successive selections strictly increase across and within all blocks for sufficiently large initial \(T\).

## A sequence of squarefree Euler approximations

If \(x=R_v\) for some squarefree \(v\), that fixed anchor suffices in the last section below at every small radius. Otherwise take consecutive primes starting beyond a sufficiently large absolute constant and multiply their Euler factors until the first crossing below \(x\); existence follows from divergence of the reciprocal-prime series. The prefix immediately before crossing has \(y>x\), and its ideal \(T\) is at least the crossing prime and exceeds all previously used primes. Start the two-prime procedure there.

Index the completed blocks by \(j\); \(T_j=y_j/(y_j-x)\), \(t_j=\log T_j\), with \(y_j=R_{v_j}\). If \(\lambda=110/49\) and \(c_0=17/7\), then \(t_{j+1}\ge\lambda t_j-C\) and \(\log(v_{j+1}/v_j)\le c_0 t_j+C\). Increase the initial cutoff so that \(s_j=t_j-C/(\lambda-1)>0\), \(s_{j+1}\ge\lambda s_j\). As \(\sum_{i<j}s_i\le s_j/(\lambda-1)\) and \(j=O(\log t_j)\), this gives
\[
        \log v_j\le (119/61)t_j+O_x(\log t_j).
\]
At the intermediate prefix just after the first prime one has \(\log(v_jp)\le (126/61)\log Z+O_x(\log\log Z)\). Indeed \((1+119/61)/(10/7)=126/61\). Thus at every stage the denominator before a new prime is at most the old target to the power \(126/61+o(1)\), and the new prime is \(O(T)\) at an even stage or \(O(Z)\) at an odd stage. For arbitrarily prescribed small \(r\), stop at the first stage, including intermediate stages, whose gap \(R_v-x\) is at most \(r/2\). The preceding ideal is at most \(2/r\), so the resulting \(v\) has \(v\le r^{-187/61+o(1)}\), with the \(o(1)\) understood as a signed term in the exponent. Along the particular radii \(r_j=2(y_j-x)\), \(t_j=\log(1/r_j)+O_x(1)\); the attained \(v_j\) satisfies \(v_j\le r_j^{-119/61+o(1)}\).

## The ordinary cylinder obstructs a local polynomial fit

Take any of those \(R_v\in[x,x+r/2]\), with \(\log v=O_x(\log(1/r))\), and put \(L_r=\log(1/r)\), \(s=\min(r/4,r/(vL_r^2))\). Prescribing the ordinary prime bits through \(1/s\) to be precisely the divisors of \(v\) has probability \(V(1/s)/\varphi(v)\gg_x1/(v L_r)\) by Mertens: \(1/s\ge v\) and \(\log(1/s)=O_x(L_r)\). The expected residual reciprocal sum is \(O(s/\log(1/s))\). Independently it is strictly less than \(s\) with probability \(1-o(1)\), so \(\mu((R_v-s,R_v])\gg_x1/(vL_r)\). This short interval is inside \([x-r,x+r]\).

A degree-\(k\) approximant of uniform error at most one has sup norm at most two. The Markov polynomial inequality rescaled from \([-1,1]\) gives \(\sup|P'|\le2k^2/r\) on the full interval (constant polynomials are included). Its variation on the short interval is \(O_k(s/r)=O_k(1/(vL_r^2))\), so its uniform error is \(\gg_{x,k}1/(vL_r)\), by comparing the two endpoints. Approximants with error above one obey the same lower bound trivially. Insert the two denominator estimates above, or the fixed denominator at an attained \(x\), to prove the stated inequalities.

This argument uses the ordinary Euler law and does not assume a supporting slope, a derivative, or an arithmetic property of the real centre. A second derivative in the Peano sense is excluded; the finite-positive-first-derivative statement would require finer control. The companion check-two-prime-peano-obstruction.cjs exercises the prime-pair formula and the exponent comparisons using exact arithmetic.

## Separate half-intervals, with common radii

The same statements hold separately on \([x-r,x]\) and \([x,x+r]\), with a common sequence of radii in (1) on both sides, even when independent polynomials are allowed on the two half-intervals. Here are the details of the signed modification, obtained by applying the gap audit simultaneously at two translated targets.

Write \(G=\lceil T^{30/49}\rceil\asymp X^{3/7}\). On the original positive first-prime candidate list require both \([Z+G,Z+2G]\) and \([Z-2G,Z-G]\) to contain a prime, denoted by \(q_+,q_-\), respectively. In the squared-gap count use the two translated lists of left endpoints \(Z+G\) and \(Z-2G\). Each translation is the same for every candidate at this scale, so each list retains the spacing \(\gg X^{3/5}\). A failed interval lies in a gap of length at least \(G\); the union of both rejected lists is still smaller than the prime supply. Continue the process with \(q_+\), and keep \(q_-\) as a separate left-hand witness. Both \(q_\pm\) exceed \(p\) for large \(T\). In the initial crossing for an attained \(x\) start strictly above the largest prime of its unique squarefree support, so that equality in the initial crossing is impossible. Uniqueness follows by cancelling common prime factors in two Euler products and considering the largest remaining prime. Exact \(x\) is avoided on the continuing path because all its chosen jumps leave strictly positive gaps.

For the ratio \(y_1=y(1-1/p)\) immediately before the second prime, the two resulting signed gaps are
\[
       y_1(1-1/q_\pm)-x=y_1(q_\pm-Z)/(q_\pm Z).
\]
They have opposite signs and absolute values \(\asymp_x G/X^2\asymp_x T^{-110/49}\). Both denominators cost the same order in logarithms. At the first-prime intermediate step also keep one prime \(p_-\in[T-2T^{4/7},T-T^{4/7}]\), supplied by the same Guth--Maynard corollary. This new first-prime sibling exceeds all previously selected primes: after a block the next ideal grows faster than the last prime, and the finite initial bootstrap can discard the first block. The first-step sibling gaps have absolute values \(\asymp_x T^{-10/7}\), of opposite signs. Thus at every intermediate and completed stage we have two signed anchors at comparable distances, with the same height bound used above, and the continued positive gap comparable to the maximum of their two distances.

For any small \(r\), stop at the first paired stage with both gaps at most \(r/2\). At the previous stage the maximum exceeded \(r/2\); comparability again bounds the old positive ideal by \(O_x(1/r)\), giving the all-radii denominator exponent \(187/61\). Along completed block radii \(r_j\) twice the larger absolute gap, both denominators have exponent \(119/61\). For the short left-of-anchor cylinder at a positive anchor use \(s=\min(|R_v-x|/2,\ r/(vL_r^2))\). At the arbitrary-radius stop this extra cap retains \(\log(1/s)=O_x(L_r)\), since both step gaps are bounded below by a fixed power of \(r\) from the upper bound on the old ideal and the lower bound on the selected offset. At the completed-block radii comparability gives the same conclusion immediately. The negative anchor's cylinder sits wholly on the negative side by using \(s\le r/4\). The polynomial Markov bound on either half-interval changes only its fixed constant. Thus each one-sided second Peano expansion already fails, and (1) holds on both sides at the same scales. This last conclusion concerns one-sided quadratic expansions of the values of \(F\); it makes no assumption about classical differentiability in a punctured neighborhood.
