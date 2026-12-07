# Uniform upper bounds for marked neighbourhoods of attained ratios

Fix a rational \(x=A/B\in(0,1)\), a bounded interval \(I\), and \(0<a<b<\min(1,t,e)\) with \(b/a<1.1\). Let \(H=1/h\), \(R_d=\varphi(d)/d\), \(y=-\log x\), and let \(N\) count selected primes in \([H^a,H^b]\). Use the ordinary Euler law \(X\) or its prefix \(X_t\) through \(H^t\). Let \(E_z\) require \(X\) or \(X_t\) in \(z+I/H\), \(|z-x|\le C_0H^{-e}\). All bounds are uniform in these moving \(z\). Use any fixed integer \(j\) large enough for the many-prime kernel in high-factorial-all-cutoff-tangents.md; increasing it if necessary gives \(aj\ge1\).

## Fixing only the small primes

Write \(d=\prod_{p<H^a}p^{B_p}\). For every fixed admissible small label \(d_0\) the following bound holds without any derivative hypothesis:
\[
 \Pr(E_z,\ N\ge j,\ d=d_0)
 \ \ll\ {h\over [B\varphi(d_0)-Ad_0](\log H)^2}.                      \tag{1}
\]
The event is empty when the bracketed defect is nonpositive. Primes outside the specified small prefix are free. Thus a list of small labels of total positive reciprocal defect \(o((\log H)^2)\) contributes \(o(h)\), even when it is chosen using the moving target. If \(x\) has a finite positive derivative, the uniform high-count lower theorem gives total mass \(\gg h\) in this sector. Its conditional maximum probability for one small label is \(O((\log H)^{-2})\).

Here are the details. Designate the \(j\) smallest selected primes from the band. Use dyadic cells of these primes with lower scales \(Q_i\), and write \(Q=\min Q_i\). Retain the other \(\ell\) selected primes from \([H^a,H^t]\) as an unordered set. All of these extra primes are at least \(Q\), since those in the band exceed the designated minimum and those above the band exceed it also. In the full-law case denote the remaining log tail beyond \(H^t\) by \(T\); take \(T=0\) in the finite case.

After fixing the extra primes and \(T\), the sum of the odds products for the \(j\) designated variables which hit the fine interval is
\[
 \ll h Q\prod_{i=1}^j {1\over\log Q_i}.                              \tag{2}
\]
Indeed use nonnegative smooth majorants for the dyadic cells and the fine interval. The cited many-prime Fourier estimate gives a uniformly bounded fine density after normalization of each variable to probability and rescaling the log coordinate by \(Q\). The log image of \(z+I/H\) has length \(O(h)\) uniformly. The estimate applies to any real translate. Dropping mutual distinctness, their zero-bit restrictions, and their ordering only increases this upper bound. Constants in (2) are uniform in all dyads in the fixed band.

Put \(\Delta=\log(R_{d_0}/x)\). Any actual hit implies
\[
      c_1\le Q\Delta\le C_1(j+\ell+H^bT+1).
\]
For the lower bound at least one designated prime is in \([Q,2Q]\); the shift \(O(H^{-e}+h)\) is \(o(1/Q)\), and all remaining jumps are nonnegative. For the upper bound each of the selected primes in the finite part has jump \(O(1/Q)\). In particular \(\Delta>0\), \(R_{d_0}>x\), and \(\Delta\asymp_x R_{d_0}-x\). For each \(\ell,T\) there are \(O_j(1+\log(2+\ell+H^bT))\) possible choices of minimum dyad. One designated variable must occupy it, contributing \(O(1/\log H)\) in (2); summing the other \(j-1\) dyad odds costs \(O_{a,b,j}(1)\). Also \(Q\ll_x (j+\ell+H^b T+1)d_0/(B\varphi(d_0)-Ad_0)\).

The exact finite atom weight contains \(V(H^t)/\varphi(d_0)\ll_x1/(d_0\log H)\), in addition to all selected upper odds. The sum of the extra prime products at fixed \(\ell\) is at most \(C_{a,t}^{\ell}/\ell!\) by Mertens, after their restrictions are removed. The first two moments of \(H^bT\) are bounded for \(t>b\), by independence and \(\sum_{p>H^t}w(p)/p\ll H^{-t}\), \(\sum_{p>H^t}w(p)^2/p\ll H^{-2t}\). Combining these bounds absorbs all dependence on \(\ell,T\) and gives (1). The same proof applies if the target \(x\) itself is attained: a zero-defect background makes the positive designated jumps too large for the target tolerance.

## Neighbours of a polynomial-size attained anchor

Suppose \(m\) is squarefree, \(m\le H^D\) for fixed \(D\), \(|R_m-x|\le C_0 H^{-e}\), and put \(d_m=\prod_{p\mid m,\ p<H^a}p\). One may take \(z=R_m\) in particular.

1. **All low deletions.** The portion of \(E_z,N\ge j\) for which \(d\) is any divisor of \(d_m\) has probability \(O(h/(\log H)^2)\). All higher primes may still vary. Indeed if a deleted prime \(p<H^{a/2}\) occurs then \(R_d\ge R_m/(1-1/p)>x+cH^{-a/2}\) for large \(H\). Compensation requires \(\sum_{q\ge H^a}B_qw(q)\gg H^{-a/2}\). The exponential moment at parameter \(H^a\) is \(O(1)\), since \(H^a w(q)=O(1)\) here and the log moment is \(\ll H^a\sum_{q\ge H^a}q^{-2}=O(1)\). The exceptional probability is \(O(\exp[-c'H^{a/2}])\). Otherwise every deleted prime belongs to a set of at most \(2D/a\) factors of \(m\), leaving a bounded number of possible small labels. Sum (1).

2. **One arbitrary low insertion and any fixed number \(r\) of low removals.** This entire class contributes \(O_{D,r}(h\log\log H/(\log H)^2)\). A weaker \(O_{D,r}(h/\log H)\) uses only a harmonic sum over integers. Again all upper primes may vary.

To prove 2, remove the exceptional upper-tail event just bounded (with a suitable fixed threshold multiple). Any hit left over has \(R_d=x+O(H^{-a/2})\). Also \(R_{d_m}=x+O((\log H)H^{-a})\), since \(m\) contains at most \(O_D(\log H)\) upper factors. After cancelling changed primes occurring on both sides, \(R_d/R_{d_m}\) is a product of \(s\le r+1\) distinct Euler factors to exponents \(\pm1\), within \(O(H^{-a/2})\) of one.

For completeness, if such a nonempty signed product has distance \(\le\eta\) from one, its smallest prime is \(\gg_s\eta^{-1/2^{s-1}}\). Sort the primes \(q_1<\dots<q_s\). Every nonempty initial product is different from one by its \(q_i\)-valuation, and has denominator at most \(D_i=\prod_{l\le i}q_l\). The remaining factors can change it by at most \(C_s/q_{i+1}\). As long as \(D_i<1/(2\eta)\), this forces \(q_{i+1}\le2C_sD_i\). The final product has \(D_s\ge1/\eta\). Iterating \(D_{i+1}\le2C_sD_i^2\) up to the first crossing proves the bound. Thus every genuine removed factor exceeds \(H^\delta\) for some fixed \(\delta=\delta(a,r)>0\) at large \(H\), and there are at most \(D/\delta\) such factors of the anchor. There are a bounded number of possible deletion results \(u\).

The no-insertion case then follows from (1). For inserting one low prime \(p\nmid u\) the positive defect is
\[
 k_{up}=p k_u-B\varphi(u),\qquad k_u=B\varphi(u)-Au>0 .
\]
For each fixed \(u\), the sum of \(1/k_{up}\) over all eligible primes is \(O(1+\log\log H/k_u)\). There is at most one integer within unit distance above the real root \(B\varphi(u)/k_u\), contributing at most one by integrality. On successive ranges where the distance above the root is between \(2^l\) and \(2^{l+1}\), Brun–Titchmarsh bounds the prime count by \(O(2^l/(1+l))\), uniformly in the root. Here \(p<H^a\). Sum over \(l\); using all integers instead gives \(O(1+\log H/k_u)\). Applying (1) and summing over the bounded set of deletion results proves 2.

3. **All low insertions without removals.** The same \(O(h/(\log H)^2)\) bound holds when \(d\) is an arbitrary multiple of \(d_m\). Indeed \(m\) has at most \(D/a\) factors exceeding \(H^a\), so \(R_{d_m}-R_m=O(H^{-a})\). A newly inserted low prime \(p\) lowers \(R_{d_m}\) by at least \(R_{d_m}/p\); any further marks can only lower it. Since both \(R_m\) and the moving \(z\) are \(O(H^{-e})\) from \(x\), a hit requires every such \(p\ge c_*H^a\) for a fixed \(c_*>0\). Choose \(a'<a\) with \(b/a'<1.1\); for large \(H\) the small prefix below \(H^{a'}\) is therefore precisely the corresponding anchor prefix. Use \(j\) at least the two fixed smoothing thresholds, for \([a,b]\) and \([a',b]\). The old band count being at least \(j\) implies the enlarged band count is at least \(j\), so (1) at the new cutoff proves the bound. Equivalently the dyad proof allows the lower scale \(c_*H^a\), which changes the exponent margin by \(O(1/\log H)\).

Thus even an attained target selected after inspecting a polynomial-size anchor cannot force an excessive high-count fine mass using these classes of near-coincident patterns. Multiple unrestricted low insertions or large unrelated families of small prefixes are outside these exclusions.

## Uniform upper bound from the coarse masses

A second, complementary bound applies on any compact interior set, also without a derivative assumption. In log coordinates use the full law or the prefix \(Y_t\) and denote it by \(W\). If \(E_z\) means a fine log window at \(z\) of bounded normalized length, then
\[
 \Pr(E_z,N\ge j)\ll h\sum_{Q_1,\ldots,Q_j}
 {\;Q\,\Pr(|W-z|\le C_j/Q)\over\prod_i\log Q_i},\qquad Q=\min Q_i.    \tag{3}
\]
Indeed bound the indicator of the high-count sector by the \(j\)-th binomial coefficient of \(N\). Palm-delete a tuple of distinct primes; drop its exclusion bits for an upper bound and enlarge the positive sum to independent designated primes. The remaining configuration then has exactly the original law \(W\). Apply (2) conditionally and retain its support \(|W-z|\le C_j/Q\).

For any \(\theta>0\), the sum with numerator \(Q^\theta\) in place of its displayed numerator is \(O(H^{b\theta}/(\log H)^j)\): when the minimum dyad is \(l\) doublings below the top dyad there are \(O_j((l+1)^j)\) choices left, dominated by the geometric decay. The same sum with numerator one is \(O(1)\). Classical compact interior concentration at scale \(1/Q\) is \(O(1/\log Q)\); for a finite prefix the independent post-\(H^t\) tail is at most \(1/Q\) with probability bounded below. It follows that (3) is
\[
 O\big(hH^b/(\log H)^{j+1}\big).
\]
Uniformly within \(O(H^{-b})\) of a fixed nonattained rational in the ratio coordinate, the W28 rational Farey bound gives \(O(hH^{b/2}/(\log H)^{j+1/25})\), since the prefix cutoff is at most \(Q^{O_{a,t}(1)}\). Finally, a finite symmetric upper density at \(y\) alone gives \(O_y(h[1+|z-y|H^b/(\log H)^j])\) for \(z\) near \(y\), using \(\Pr(|W-z|\le C_j/Q)\ll_y |z-y|+1/Q\); no positive derivative is required for this bound.

The marked two-sided asymptotic at a true finite positive derivative is consistent with these estimates. In particular it can coexist with a large unmarked cusp at a nearby attained centre. Its own label with \(j\) marked primes has probability at most \(O(H^{-aj}/\log H)\) in a finite prefix when its ratio is bounded below. At the exact attained log ordinate all backgrounds in the Palm upper (3) lie strictly below that ordinate, away from the ordinary cusp generated by adding marks to its own label. A conclusion about all backgrounds would require an additional arithmetic estimate.
