# A narrow-window exclusion with unbounded cardinalities and up to 468,747 runs

Let \(T\subset[R,2R)\) have odd cardinality \(n\ge3\), where \(R=\min T\). Let \(S\) be any finite set of positive weight exponents with odd cardinality. There is no restriction on its largest exponent. If \(T\) has **at most 468,747 maximal consecutive runs**, then
\[
 W_1(S)\ne W_3(T).
\]
The lengths, spacings and total number of elements are unbounded. The same conclusion holds with any number of runs if the carry count \(g\) defined below is at most 468,747. If \(T\) has no singleton runs, this \(g\) is exactly the number of gaps with a single missing exponent.

The [earlier theorem through ten million elements](NarrowTenMillion.md) is used only for small \(n\). The large-cardinality argument is uniform and needs no search over exponent sets.

## Counting the local carries

Write \(u\) for the number of singleton runs, \(r\) for all maximal runs, and \(j\) for the number of gaps with exactly one missing exponent. Triple each run mask separately. A singleton at \(a\) gives bits \(a,a+1\). On a run \([a,a+l-1]\) of length \(l\ge2\), tripling moves its bit at \(a+1\) to \(a+l+1\), retaining every other bit. The pieces before combining them therefore have \(n+u\) bits, counted with multiplicity. The sum of their exponents exceeds \(\sum T\) by \(n\) plus the sum of the singleton starting exponents. [Earlier separated-run formula](../run-separation/RunSeparation.md)

Let \(P\) be the bit positions of \(3\sum_{t\in T}2^t\). Each elementary carry replaces two bits at \(e\) by one at \(e+1\). Thus the total number of these operations is \(g=n+u-|P|\). The loss in exponent sum at a carry is \(e-1\). The tripled mask is below \(2^{2R+2}\), so each loss is at most \(2R\).

To localize the carries, add the raw run pieces in increasing order. If the preceding run ends at \(b\), its entire processed prefix has no bit above \(b+2\), because it is less than \(3\cdot 2^{b+1}\). The next run can interact only if it begins at \(b+2\) and that bit is occupied. A new long run has its second bit vacant, so this junction consumes one carry. A new singleton has both its first and second bits present, so it consumes two. In particular, if \(a\) of the activated junctions land on singletons, then \(g-a\le j\), \(a\le u\), \(g\le2j\), and \(g-u\le j\). If every run is long, each preceding processed run retains its final bit at \(b+2\), giving exactly one carry at every such junction.

## The possible gap between factorial orders

In any collision, the ordinary bits below \(2R+2\) are exactly \(P\), by the [linear-prefix congruence](../prefix-cardinality/PrefixCardinality.md). Let \(h=|S\setminus P|\), \(c=|S|\). The remaining ordinary bits all have exponent at least \(2R+2\). Thus
\[
 c=n+u-g+h,\qquad
 \sum S-\sum T\ \ge\ n+uR-2Rg+(2R+2)h.
\]
If \(u+2h\ge2g\), then \(c\ge n\) and \(\sum S-\sum T\ge n\). For \(n\ge5\) the ordinary leading monomial exceeds the full exceptional moment: \(3\cdot2^n\ge2(n+1)(n+2)\) and \(2^R/(2^R-1)\le4/3\) in the standard leading estimate. The triple case is already covered by the earlier theorem.

Suppose \(u+2h<2g\). Put \(d=|c-(n+2)|\), \(b=\min(g,r)\), and \(N=n+b+2\). Then
\[
 d\le b+2,\qquad \max(c,n+2)\le N,\qquad R\ge n+d-2.
\]
If \(c\le n+2\), one has \(d=2+g-u-h\le2+j\), and also \(d\le2+g\). There are at least \(j\) missing positions in the window, giving \(R\ge n+j\ge n+d-2\). If \(c>n+2\), then \(d<u/2-2<g\) and \(u\le r\). Also \(c<n+u/2\), so \(c\le N\). The window contains at least \(r-1\ge u-1\) missing positions, hence \(R\ge n+u-1\ge n+d-2\).

## Separation of the odd parts

The equal-order case \(d=0\) is YizhiJiao's [canonical equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145). For unequal odd orders \(d\ge2\), let \(D\) be the ratio of the larger factorial to the smaller and let \(O\) be its odd part. Its \(d\) consecutive factors contain an odd integer greater than one, so \(O>1\). For every dyadic translate, the ratio between the larger and smaller of \(O\) and a power of two is at least \(1+1/O\). The normalized leading bounds require a strict ratio below \(2^R/(2^R-1)\). Thus \(O<2^R\) excludes equality.

The \(d\)-term product \(D\) is divisible by \(d!\), so \(v_2(D)\ge d-\operatorname{popcount}(d)\). Since \(2^{\operatorname{popcount}(d)}\le d+1\), it follows that
\[
 O\le (N/2)^d(d+1).
\]
In particular the necessary inequality \(O\ge2^R\) fails whenever
\[
 4(N/4)^d(d+1)<2^n .
\]
This is an additional shape-dependent test beyond the constant in the theorem.

Set \(n_0=10{,}000{,}002\), \(b_0=468{,}747\), \(d_0=b_0+2\). At \(n=n_0\),
\[
 (n_0+b_0+2)^3=1{,}147{,}320{,}122{,}485{,}382{,}968{,}751<2^{70},\quad
 d_0+1<2^{19},\quad
 64d_0+63=29{,}999{,}999<3n_0 .
\]
These inequalities give \(4((n_0+b_0+2)/4)^{d_0}(d_0+1)<2^{n_0}\). As \(n\) increases by one, the left side grows by a factor \((1+1/(n+b_0+2))^{d_0}<2\). Indeed the binomial expansion is bounded by the geometric series with ratio \(d_0/(n+b_0+2)\le1/2\), with a strict inequality for the finite sum. Induction establishes the inequality for every \(n\ge n_0\). Decreasing \(b,d\) only decreases the left side. This proves both stated unbounded-cardinality conclusions. The [ten-million theorem](NarrowTenMillion.md) covers every remaining odd \(n\).

A separate integer control checks every odd normalized mask of width at most 18 and odd cardinality at least five. Its 65,399 masks account for 139,234 one-hole junctions and 128,338 actual carries. It verifies the weighted identity, the location of every carry and the three residual inequalities, as well as the numerical induction base. [Control source](verify_carry_count.cjs) · [Exact output](carry-count-check.json)
