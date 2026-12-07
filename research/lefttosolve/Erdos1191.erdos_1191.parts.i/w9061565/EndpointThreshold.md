# The individual endpoint threshold in the bounded-growth construction

Let \(A\) be the perfect difference set constructed from successive quadratic Sidon blocks in [AllWidthEarlyCoverage.md](AllWidthEarlyCoverage.md). For each positive integer \(d\), let \(b_d\) be the upper endpoint of its unique representation \(d=b_d-a_d\) in \(A\). For \(g\colon\mathbb N_{>0}\to[0,\infty)\), write
\[
E_g(W)=\#\{1\le d<W:b_d<g(d)\}.
\]
All widths \(W\) are positive integers. This paper proof concerns the specified set \(A\).

**Theorem.** Every fixed \(\lambda>0\) gives
\(\liminf_{W\to\infty}E_{\lambda d^2}(W)/W>0\).
Every \(g(d)=o(d^2)\) gives \(\liminf_{W\to\infty}E_g(W)/W=0\), including functions without a monotonicity assumption. For every \(\beta>1\),
\[
\limsup_{W\to\infty}\frac{E_{d^\beta}(W)}{W}\ge\frac1{16}.
\]
In particular, the lower density for the power \(d^\beta\) is positive exactly when \(\beta\ge2\). For \(1<\beta<2\) the lower density is zero and the upper density is positive.

## Block parameters

At scale \(N=2p^2\), the construction retains \(M\ge p/2\ge\sqrt N/3\) of the \(p\) marks of a quadratic Sidon block in \([2N,3N)\). It then inserts a pair realizing the least missing positive difference. After that insertion every mark constructed so far is at most \(12N+4\le16N\). If \(N'\) is the next scale, then
\[
20{,}000N^2\le N'\le80{,}000N^2.
\]
The next block begins at or above \(2N'\), and all later insertions are larger. Thus every representation with upper endpoint below \(2N'\) has both endpoints at most \(16N\). These properties, together with uniqueness of positive differences, suffice for the estimates below.

## Every positive multiple of the square

Fix \(\lambda>0\). For \(W\le N\), partition the block interval into \(\lceil N/W\rceil\le 2N/W\) consecutive bins, each containing at most \(W\) integers. Cauchy–Schwarz applied to their occupancies gives at least
\[
\frac12\left(\frac{M^2}{\lceil N/W\rceil}-M\right)\ge \frac{W}{36}-\frac{\sqrt N}{2}
\]
pairs in the same bin. Their positive differences are distinct and below \(W\). Discarding at most \(\sqrt{3N/\lambda}\) difference labels leaves only pairs with \(b_d<3N<\lambda d^2\). Consequently
\[
E_{\lambda d^2}(W)\ \ge\ \frac{W}{36}
 -\left(\frac12+\sqrt{3/\lambda}\right)\sqrt N.
\]

Take \(K_\lambda=128(1+\lambda^{-1/2})\). The elementary bound
\((1/36-1/100)K_\lambda\ge 1/2+\sqrt{3/\lambda}\) gives \(E_{\lambda d^2}(W)\ge W/100\) whenever \(K_\lambda\sqrt N\le W\le N\). These intervals are nonempty for all sufficiently large stages. For a width \(N\le W<K_\lambda\sqrt{N'}\), monotonicity of \(E_{\lambda d^2}\) gives \(E_{\lambda d^2}(W)\ge N/100\). Since \(K_\lambda\sqrt{N'}\le200\sqrt2\,K_\lambda N\), all sufficiently large widths satisfy
\[
\frac{E_{\lambda d^2}(W)}{W}\ \ge\ \frac{1}{20{,}000\sqrt2\,K_\lambda}.
\]
An eventual lower bound \(g(d)\ge\lambda d^2\) gives the same lower-density conclusion, since only finitely many labels can be affected before that bound starts.

## Every subquadratic cutoff has zero lower density

Fix a positive integer \(m\). Because \(g(d)=o(d^2)\), choose \(D_m\) so that \(g(d)\le d^2/m^2\) for every \(d\ge D_m\). For every sufficiently large stage \(N\), all finitely many \(g(d)\) with \(d<D_m\) are at most \(N^2\). At the width \(W=mN\), the remaining labels \(D_m\le d<W\) also satisfy \(g(d)<N^2\). Thus \(b_d<g(d)\) implies \(b_d<2N'\). Such a difference is at most \(16N\), by the endpoint bound for the completed prefix. Along these widths,
\[
\frac{E_g(mN)}{mN}\le\frac{16}{m}.
\]
Taking the lower limit over all widths gives an upper bound \(16/m\) for every fixed \(m\). Letting \(m\to\infty\) proves the claim.

For the powers there is one common sequence of thin widths. At \(W=\lfloor N\log N\rfloor\), every fixed \(0<\beta<2\) satisfies \(W^\beta=o(N^2)\), so \(E_{d^\beta}(W)\le16N\) at all sufficiently large stages. The ratio tends to zero along this sequence for each such \(\beta\).

## Positive upper density for superlinear powers

At \(W=N\) all \(\binom M2\) positive differences of the retained block are distinct and below \(N\). Since \(M\ge p/2\) and \(N=2p^2\),
\[
\binom M2\ \ge\ \frac{p^2}{8}-\frac p4=\frac N{16}-\frac p4.
\]
For fixed \(\beta>1\), removing the at most \((3N)^{1/\beta}=o(N)\) labels \(d\le(3N)^{1/\beta}\) ensures \(b_d<3N<d^\beta\) for all remaining labels. This gives the stated upper-density bound along the block widths. For \(\beta\le1\) the early set is empty because \(a_d\ge1\) gives \(b_d>d\ge d^\beta\). For \(\beta\ge2\), \(d^\beta\ge d^2\), and the square estimate applies.

The quadratic blocks and collision-removal method come from W69's localized-block construction, which uses the classical Erdős–Turán block. W69's perfect-localization construction inserts the least missing difference and obtains nearly full coverage on selected intervals. The threshold above uses the two-sided relation \(N'\asymp N^2\) in the bounded-growth construction, both to interpolate the square estimate across every large width and to leave widths with few earlier endpoints. [W69 localized blocks](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/LOCALIZED-BLOCKS.md) · [W69 perfect localization](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/PERFECT-LOCALIZATION.md)
