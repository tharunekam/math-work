# Natural density under a small-cofactor tail condition

## Statement

Choose one residue \(a_q\bmod q\) for each modulus \(q\) in a set \(\mathcal Q\) of distinct positive integers. If \(1\in\mathcal Q\), its class excludes every positive integer, so suppose all moduli exceed one. Write each \(q>1\) as \(q=d_qp_q\) for a designated prime divisor \(p_q\), which can be reused without restriction. Suppose there is a function \(D(X)\to\infty\), \(D(X)=o(\log X)\), such that
\[
 \sum_{\substack{q\le X\\d_q>D(X)}}\frac1q\longrightarrow0. \tag{1}
\]
Then
\[
 B=\{n\ge1:\exists q\in\mathcal Q,\ q\le n,\ n\equiv a_q\bmod q\}
\]
is approximable from inside by finite subfamilies in upper **natural** density. Its natural density equals the Haar measure of the union of the full cylinders \(C_q=\{z: z\equiv a_q\bmod q\}\) in the profinite integers. The survivor set has the complementary density.

Hypothesis (1) holds whenever
\[
 A(X)=\sum_{q\le X}1/p_q=o(\log X)
\]
by taking \(D(X)=\sqrt{(1+A(X))\log X}\). In particular it holds for any system of distinct prime representatives by Mertens' theorem. It also holds whenever \(d_q=o(\log q)\) along the selected moduli: take a slowly growing envelope of \(\max_{q\le X} d_q=o(\log X)\). All these statements allow arbitrary residues. The case of general moduli, without (1), remains open.

## Moving periodic cutoff for the exceptional moduli

First take \(p_q\le d_q\). Their subfamily with \(d_q\le D\) has \(q\le D^2\) and common period dividing \(L_D^2\), where \(L_d=\operatorname{lcm}(1,\ldots,\lfloor d\rfloor)\). Chebyshev's estimate gives \(\log L_D=O(D)\). The periodic union approximates its integer sample in \([1,X]\) with count error at most \(L_D^2\); delaying activation changes at most \(D^2\) integers. For \(D=D(X)\), both are \(o(X)\). The entire contribution from \(d_q>D(X)\) is at most \(X\sum_{q\le X,\,d_q>D}1/q=o(X)\), since an active class contributes at most \(\lfloor X/q\rfloor\) integers. The finite-family Haar measures for \(d_q\le D\) increase to that of the whole exceptional union as \(D\to\infty\). This proves the claim for this subfamily, including internal approximation by finite subfamilies.

## Prime-coordinate probabilities for the remaining moduli

Now take \(p=p_q>d=d_q\), and \(b_{p,d}=a_{dp}\bmod p\). For fixed \(p,d\), let \(F_{p,d}\) be the set of \(z\) meeting the parent condition \(z\equiv a_{dp}\bmod d\), but failing all matching parent conditions for pairs \((p,d')\) with the same digit \(b_{p,d'}=b_{p,d}\) and \(d'<d\). The conditions here and below use only selected moduli. This set depends on residue classes modulo \(L_d\) and only on coordinates at primes smaller than \(p\). For the same \(p,b\) these sets are pairwise disjoint. A success at integer \(n\) witnessed by \(dp\le n\) therefore has a witness of the same \(p,b\) with some \(d'\le d\) and \(n\in F_{p,d'}\). The replacement modulus \(d'p\) is active.

Reveal Haar prime coordinates in increasing order, including all powers of a prime when its coordinate is revealed. Before revealing the \(p\)-coordinate, the conditional probability to hit any modulus with tag \(p\) is
\[
 f_p(z)=\frac1p\sum_{d}1_{F_{p,d}}(z).
\]
Indeed for each digit the sum of its indicators is either zero or one. The digit at \(p\) is independent and uniform. On the Haar survivor set \(G\setminus U\), where \(U=\bigcup_{q:p_q>d_q} C_q\), one has \(\sum_p f_p<\infty\) almost everywhere. To see it, the process equal to the indicator of no success so far times \(\exp(\sum f_p)\) is a nonnegative supermartingale, since \((1-f)e^f\le1\). Fatou rules out unbounded accumulated hazard on a positive measure of infinite survivors. This also handles \(f=1\).

Fix an old prime cutoff \(J\). The full cylinders with \(p\le J\) have finite union \(U_J\), since \(d<p\). Their delayed union agrees eventually with the full one. For \(t\ge1\) set
\[
 S_{J,t}=\sum_{d\le t}\sum_{p>J}\mathbf1_{F_{p,d}}/p,\qquad
 S_{J,\infty}=\sum_{p>J} f_p .
\]
For finite \(t\) this quantity depends only on residue modulo \(L_t\), including on cells where the sum is infinite. Let \(h>0\). Since \(S_{J,\infty}\to0\) almost everywhere on \(G\setminus U\), continuity of Haar measure from above gives
\[
 \mu(\{S_{J,\infty}>h\}\setminus U_J)\longrightarrow0 \quad(J\to\infty).
 \tag{2}
\]

## Counting the low-cofactor part at the actual cutoff

Fix \(X\), \(D=\lfloor D(X)\rfloor\). By (1) drop \(d>D\) at \(o(X)\) total cost. The high-weight set \(\{S_{J,D}>h\}\setminus U_J\) has period dividing \(L_D\operatorname{per}(U_J)\). Its relative count through \(X\) is at most the measure in (2) plus \(O_J(L_D/X)\); the fixed head activation costs \(O_J(1/X)\).

For a low-weight hit, choose an earliest matching \(d\le D\) at its prime and digit as above. Then \(n\in F_{p,d}\cap\{S_{J,d}\le h\}\). Along \(n=a+dp k\), \(0\le a<dp,\ k\ge1\), this guard has period dividing \(L_d\) and density \(\rho_{p,d}\) equal to its Haar probability conditional on \(z\equiv a\bmod d\). Indeed \(\gcd(dp,L_d)=d\), since \(p>d\); running \(k\) traverses all classes modulo \(L_d\) in this parent residue. The guarded progression contributes at most
\[
  \rho_{p,d}\,X/(dp)+L_d .
\]
All such main coefficients for \(p>J\), on summing over arbitrary \(d\), total at most \(h\). In fact their sum is the Haar integral of
\[
 \sum_{d\ge1}\left(\sum_{p>J}\frac{\mathbf1_{F_{p,d}}}{p}\right)
       \mathbf1_{\{S_{J,d}\le h\}},
\]
with each summand interpreted as zero when its guard fails, pointwise bounded by \(h\) because the increasing partial sums stop before their first crossing. Nonnegative summation handles infinite groups.

Choose \(c>0\) with \(L_d\le\exp(cd)\), \(K>c+1\), \(R=\sqrt{\log X}\). **Use a separate prime threshold for each parent**, \(Y_d=X\exp(-Kd-R)\). For \(d\le D=o(\log X)\) we have \(\log Y_d\ge\tfrac12\log X\) for all sufficiently large \(X\). For \(p\le Y_d\) the total of the count errors, divided by \(X\), is bounded by
\[
 X^{-1}\sum_{d\le D}L_dY_d
 \le e^{-R}\sum_{d\ge1} e^{-(K-c)d}=o(1).
\]
There is at most one child for each pair \((p,d)\). For \(Y_d<p\le X\), bound the activated count directly by \(X/(dp)\). The prime estimate \(\pi(t)\ll t/\log t\) and partial summation on \((Y_d,X]\) give
\[
 \sum_{Y_d<p\le X}\frac1p
 \le \frac{\pi(X)}{X}+\int_{Y_d}^X \frac{\pi(t)}{t^2}\,dt
 \ll\frac{1+Kd+R}{\log X}.
\]
Thus the discarded high-prime relative counts sum to
\[
 \ll \frac{D+(1+R)(1+\log(D+1))}{\log X}=o(1).
\]
Overcounting children with \(dp>X\) in these upper bounds is harmless.

Taking \(\limsup_{X\to\infty}\), the relative mass outside the fixed old head is at most \(\mu(\{S_{J,\infty}>h\}\setminus U_J)+h\). First let \(J\to\infty\), then let \(h\downarrow0\). The good subfamily is internally approximable in upper natural density. Combining the two subfamilies preserves this property by the union bound. Each finite delayed family has its full periodic natural density, so the asserted equality with Haar and the existence of the survivor density follow.

The predictable-probability construction is shared with [the companion logarithmic proof](LargestPrime.md). The parent-dependent prime thresholds, the count-error estimates, and the moving cutoff for moduli with \(p\le d\) give the natural-density strengthening.

The prior [prime filtration note, equations (1)–(2)](https://erdosproblems.ai/wiki/research/erdos_25/prime_filtration) gives the prime-coordinate conditional hit probabilities and a survivor entropy bound. The ownership convention, stopped cofactor sum and transfer to activated integer counts here use that same conditional-probability viewpoint.
