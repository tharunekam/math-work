# Summing positive rational defects with large cancellation

Fix a nonattained rational \(x=a/b\in(0,1)\) in lowest terms. For squarefree \(m\), write
\[
g=\gcd(m,\varphi(m)),\qquad D=m/g,\qquad u=\varphi(m)/g,\qquad e=bu-aD.
\]
If \(e>0\), the raw defect is \(ge\), and \(A=bu/e=1+aD/e>1\). Fix \(\varepsilon>0\). Then the sum
\[
\sum_{m}\frac1{g e\log^2(2A)}
\tag{1}
\]
converges over all such patterns with sufficiently large \(D\) and
\[
 g\ge \frac{D}{\log D}\,(\log_3 D)^{2+\varepsilon}.
\tag{2}
\]
Here \(\log_j\) denotes the \(j\)-fold iterated logarithm. Restricting to the required roots \(P^+(m)<A\) only decreases the sum. Bounded denominators contribute finitely many patterns. The proof below uses three known results from [Erdős, Luca and Pomerance](https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf): Lemma 1 gives uniqueness of a squarefree pattern with reduced pair \((u,D)\) and \(2^{\max(0,\omega(m)-2)}\mid u\). Theorem 4 bounds the number \(G(D)\) of occurring numerators for each \(D\) by \(\log G(D)\le(1+o(1))\log D\,\log_3 D/\log_2D\) when \(G(D)>0\). Theorem 6 gives \(\#\{D\le X:G(D)>0\}\sim e^{-\gamma}X/\log_3X\).

Set \(X=2^j\), \(X\le D<2X\), and \(L_i=\log_i X\), discarding finitely many initial boxes. Put \(R=\sup D/g\) over retained patterns in the box. Fixed \((D,e)\) determines \(u\) and hence at most one pattern.

**Small reduced defect.** Suppose \(1\le e\le\sqrt D\). Then \(0<r_m-x=e/(bD)\le1/(b\sqrt D)\) and \(\log(2A)\asymp_{a,b} L_1\). With \(s=\omega(m)\), the [rational prefix gap](prime-count-barrier.md) at radius \(1/(b\sqrt D)\) yields
\[
L_1\ll_b 2^s\log(2bs).
\]
When \(s>2\log L_1\), \(2^s\ge L_1\) for large \(X\); otherwise \(\log(2bs)\ll_b L_3\). In either case \(2^{s-2}\gg_b L_1/L_3\). Choose a power of two \(2^t\asymp_b L_1/L_3\) no larger than this lower bound for any feasible pattern. Put \(Q=b2^t\). Every eligible reduced defect satisfies \(e\equiv-aD\pmod Q\).

Let \(e_0(D)\in\{1,\ldots,Q\}\) represent that residue, choosing \(Q\) when the residue is zero. Its reciprocal summed over the entire denominator box is
\[
\sum_{X\le D<2X}\frac1{e_0(D)}\ll_a (X/Q+1)\log(2Q)\ll_a X\log(2Q)/Q .
\]
Indeed for each representative \(s\), the congruence \(aD\equiv-s\pmod Q\) gives at most \((X/Q+1)\gcd(a,Q)\) solutions in the box, and \(\gcd(a,Q)\le a\) is fixed. The least residue need not actually be a defect.

For all other eligible defects at a fixed occurring \(D\), order the corresponding integers \(e=e_0(D)+iQ\), \(i\ge1\). There are at most \(G(D)\) of them, so their total reciprocal weight is at most \((1+\log G(D))/Q\). Only \(O(X/L_3)\) denominators occur. Combining the two bounds gives
\[
\sum_{D\sim X}\ \sum_{1\le e\le\sqrt D,\ \mathrm{eligible}}\frac1e
\ll_{a,b}\frac{X\log(2Q)}Q+
\frac{X}{L_3}\frac{1+L_1L_3/L_2}{Q}
\ll_{a,b} X\frac{L_3}{L_2}.
\]
Here \(\log(2Q)\ll L_2\) and \(L_2^2\ll L_1\). Multiplying by \(O(R/(XL_1^2))\) bounds the small-defect contribution per box by \(O(RL_3/(L_1^2L_2))\). Under (2), this is \(O(1/(L_1L_2 L_3^{1+\varepsilon}))\), summable over \(X=2^j\) by the integral test.

For comparison, summing over every integer \(D\) for each \(e\le\sqrt{2X}\), without using either the numerator count or sparsity of denominators, gives \(O(XL_3)\) for the reciprocal double sum. That simpler estimate gives convergence when \(g\ge D(\log_2D)(\log_3 D)^{2+\varepsilon}/\log D\).

**Large reduced defect.** For \(e>\sqrt D\) we have \(1/e<X^{-1/2}\) and \(\log(2A)\ge\log 2\). Theorem 4 gives \(G(D)\le X^{1/4}\) in every sufficiently large box. The box contribution is therefore \(O(RX^{-1/4})\), summable since \(R\ll L_1\) under (2). This completes the proof.

The [companion proof](../positive/small-defect-root-series.md) bounds all defects under the somewhat stronger threshold \(g\ge D(\log_2D)^{3+\varepsilon}/\log D\) with a smooth-number estimate in place of the maximal numerator count. It also reaches smaller \(g\) when \(e\le(\log D)^C\). I checked that argument's endpoints, common divisor, and both dyadic sums. Neither calculation controls low cancellation in general. In particular, a fixed absolute defect \(ge\) bounds \(g\) itself, leaving arbitrarily large-denominator patterns of that kind outside (2). No convergence proof for the full series or solution of Erdős 50 follows.
