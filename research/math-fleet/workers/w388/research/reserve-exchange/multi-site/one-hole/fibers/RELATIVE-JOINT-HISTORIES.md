# Joint histories of residue hits in a short part of a primorial period

Let \(P=\prod_{p\le X}p\). A phase \(b=(b_p)_{p\le X}\) assigns one class at each prime. At site \(n\), its ordered hit list consists of the primes \(p\le X\) for which \(n=b_p\bmod p\), in increasing order. The output bit is one precisely when this list is empty. Sample \(n\) uniformly among the integers of any interval \(I\) containing \(H\) sites. Compare this with the sample uniform modulo \(P\).

**Theorem 1.** Take any fixed number \(t\) of phases. If \(\log H/\log X\to\infty\), every event concerning their \(t\) output bits has interval probability equal to \(1+o(1)\) times its probability on the full period. The relative error is uniform in the phases, the interval, and the event. Every zero-probability period event is impossible on the interval.

The same comparison holds for any event on the first hit of each phase, including its prime label or the marker for no hit. There exists an absolute \(c>0\) such that one may take \(t=t(X)\le c\,\log H/\log X\), still assuming \(\log H/\log X\to\infty\). The relative error is \(O(\exp[-c'\log H/\log X])\) for an absolute \(c'>0\). Thus the comparison applies to rare events, including a single selected combination of prime labels, while measuring a number of phase queries proportional to the logarithmic interval exponent.

**Theorem 2.** For a fixed number of phases, take any number of requested initial hits in each, possibly depending on \(X\). In a specified joint outcome, let \(M\) be the product of all distinct specified hit primes; a prime prescribed by several phases occurs just once in \(M\). The comparison in Theorem 1 holds uniformly for all outcomes satisfying
\[
 \log(H/M)/\log X\longrightarrow\infty .
\]
It also holds for a union of outcomes if the lower bound on this ratio is uniform over the nonempty members. For a growing \(t\) it suffices that \(S_M=\log(H/M)/\log X\to\infty\) and \(t\le c S_M\); the relative error is \(O(e^{-c'S_M})\).

The product condition reflects actual congruence information. A legal history fixes a single residue modulo \(M\); every interval of \(M-1\) sites immediately after that residue misses the history. For example, one may prescribe first hits at any chosen primes of a single phase by setting their classes to zero and all other classes to one; zero then realizes that list, including any prescribed termination once all chosen primes have been listed. For \(t\) first-hit-only queries one can put one distinct prime \(p_i\in(X/2,X]\) in each phase, let zero realize each prescribed first hit and choose \(H<\prod_i p_i\). A whole interval of this length misses the joint record. Whenever enough distinct primes lie in this range, this shows the order \(t=O(\log H/\log X)\) is optimal in general for first-hit labels.

## The disjoint partition

Record each observed hit list through its requested length; a shorter list signifies exhaustion through \(X\). For a specified joint record, each listed prime requests one exact residue. At a prime not listed by a phase, that phase requests avoidance if its list is short or that prime precedes its last requested hit. At later primes a completed list imposes no condition. Inconsistent equalities, equalities belonging to any prohibited class, and a prohibition of every class are detected immediately.

The equalities at the remaining forced primes combine by CRT into \(n\equiv n_0\bmod M\). On writing \(n=n_0+Mj\), the \(j\) range over \(H/M+O(1)\) consecutive integers. Each other prime \(q\le X\) has \(\nu_q\le t\) prohibited classes, transported under the invertible affine map \(j\mapsto n_0+Mj\bmod q\). The full-period probability is exactly
\[
 \frac1M\prod_{\substack{q\le X\\q\nmid M}}\left(1-\frac{\nu_q}{q}\right).
\]
These records are pairwise disjoint. The relative errors for their sums use the same uniform bound as the individual records, with no factor for the number of records.

For fixed \(t\) this already reduces the claim to the classical fixed-dimension fundamental lemma of the combinatorial sieve. For example, at level \(D=h^{1/2}\), where \(h\) is the quotient interval length, the sum of the unit CRT remainders weighted by \(t^{\omega(d)}\) is \(O_t(D(1+\log D)^{O(t)})\). A direct argument proves the stronger statement with growing dimension.

## An elementary sieve uniform in the number of phases

Put \(h=H/M+O(1)\), \(S=\log h/\log X\). Assume \(S\to\infty\), \(t\le c S\) for a sufficiently small absolute \(c>0\), and \(X\to\infty\). Deal exactly with all free primes up to \(2t\); their product \(Q\) is at most \(\exp(O(t))\) by Chebyshev's bound. If \(2t>X\) the same bound applies to the product of all remaining primes. When the outcome is compatible, the initial small-prime probability is at least \(1/Q\). Decompose into its allowed residues for integer counting.

Group the remaining free primes into intervals
\[
 X^{2^{-(i+1)}}<q\le X^{2^{-i}},\qquad i=0,1,\dots .
\]
Use the finitely many nonempty bands, retaining their original indices. The sum of prime reciprocals in each is bounded by an absolute constant (Mertens' estimate, or partial summation with Chebyshev's upper bound). Consequently each \(\lambda_i=\sum_{q\in i}\nu_q/q\) is at most \(C_0t\), and every \(\nu_q/q<1/2\).

In band \(i\) let \(m_i\) be the smallest even integer at least \(S/16+4i\). The alternating sums over hit subsets through sizes \(m_i,m_i+1\) give pointwise upper and lower polynomials \(U_i,L_i\) for the no-hit indicator \(I_i\), with \(U_i\ge I_i\ge0\) and \(U_i-L_i\ge0\). Under the independent CRT law the exact band probability is \(v_i\ge e^{-2\lambda_i}\). Its relative bracket width satisfies
\[
 0\le\frac{\mathbb E(U_i-L_i)}{v_i}
 \le e^{2\lambda_i}\left(\frac{e\lambda_i}{m_i+1}\right)^{m_i+1}
 \ll e^{-(m_i+1)/2},
\]
by taking \(c\) small enough in terms of \(C_0\). It is zero for an empty or vacuous band.

The global upper and lower bounds are
\[
 \prod_i U_i,\qquad
 \prod_i U_i-\sum_i(U_i-L_i)\prod_{j\ne i}U_j .
\]
Indeed replacing successive nonnegative \(U_i\) by \(I_i\) incurs at most the displayed sum. Taking independent CRT expectations across bands, the ratio of either bound to \(\prod_i v_i\) is \(1+O(e^{-c'S})\), because the individual relative widths are summable in \(i\).

All squarefree products \(d\) in the polynomials satisfy
\[
 \log d/\log X\le\sum_{i\ge0}2^{-i}(m_i+1)\le S/8+O(1),
\]
so \(d\le h^{1/4}\) eventually. A squarefree subset belongs to at most one monomial per global product, and the number of global products is \(O(1+\log\log X)\). At a given \(d\) the number of CRT residues fixing the requested prohibited hits is \(\prod_{q\mid d}\nu_q\le d\). The integer error from evaluating either expanded polynomial on the \(h\)-site quotient interval is therefore bounded by
\[
 O\big(Q(1+\log\log X)h^{1/2}\big).
\]
This includes the exact treatment of the small primes. The independent main term is at least \(h\exp(-O(t(1+\log\log X)))=h^{1-o(1)}\). Thus integer rounding makes relative error \(O(h^{-1/3})\), which is absorbed in \(O(e^{-c'S})\). The unit discrepancy in the quotient length likewise has negligible relative error. This proves Theorem 2; for first hits \(M\le X^t\), so Theorem 1 follows after adjusting the absolute constant.

## The distance between two residue words

Let \(V(X)=\prod_{p\le X}(1-1/p)\), and \(D\) be the primes where phases \(b\) and \(b'\) differ. Throughout a full period the fraction of different bits is
\[
 2V(X)\left[1-\prod_{p\in D}\left(1-\frac{1}{p-1}\right)\right].
\]
Both phases individually have survivor fraction \(V(X)\). To survive both, a site already surviving one must avoid one more class out of \(p-1\) at each differing prime. CRT makes the conditional fractions multiplicative. Theorem 1 gives this same expression times \(H(1+o(1))\) on every \(H\)-site interval when \(\log H/\log X\to\infty\), uniformly for all phase pairs. This includes the exactly zero distance of identical phases and the smallest positive case where only the largest prime differs. Subtracting separate relative estimates for the two large survivor counts would lose precision at that smallest scale. The first-hit partition proves the relative assertion directly for the disagreement event.

## Finite check

The accompanying plain Node program evaluated all eight cases in joint-history-check.json in three ways: direct integer sampling, forward propagation of exact counts over prime residues, and the forced-prime product formula for each complete first-hit record. It checked 125,160 labeled positions, 3,372 distinct joint records and 35 independent Hamming comparisons. The depth-three, five-phase test at \(X=13\) had 1,128 different histories realized at a single position of the full period. These computations check the combinatorial formulas; the analytic estimates above are paper arguments relying on the indicated sieve inputs.

Background on the classical fixed-dimension comparison: J. C. Lagarias, Math 675, *Combinatorial sieve: fundamental lemma*, https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf. The growing-dimension argument above gives its coefficients and remainder directly.
