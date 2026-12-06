# Effective height bounds with four free exceptional marks, and at orders five and six

Let the actual exponents be positive integers, on the canonical scale \(e=i+1\). Write
\[
 W_d(A)=\sum_{I\subseteq A}(d)_{|I|}\,2^{\sum_{a\in I}a},
 \qquad (d)_q=d(d+1)\cdots(d+q-1).
\]
Fix the ordinary cardinality \(m\). If \(W_1(S)=W_3(T)\), either of the following hypotheses gives an explicit bound on **every variable exponent on both sides**.

* \(T\) consists of a fixed exceptional base \(B\) and at most four further elements. The four elements can have arbitrary spacings, order and distance from \(B\).
* All the elements of \(T\) are free, and \(1\le |T|\le6\). In particular, at the registered odd order five the bound depends only on \(m\).

The result allows every ordinary cardinality, with the bound depending on that cardinality. It imposes no adjacency or parity condition. It gives effective finiteness, leaving the finite candidate pairs to be tested. For example, when all five exceptional marks are free, the explicit bounds are 2,076,672 at \(m=3\), 81,900,000 at \(m=5\), and 1,144,790,653,440 at \(m=9\). The large constants come from a uniform determinant estimate. The cited [2,001-cardinality theorem](../leading-term/Cardinality2001.md) and [near-diagonal result](../sparse-cardinalities/CompleteTwentyOrders.md) already exclude these small odd examples outright. The fixed-order height theorem also applies outside those ranges, and a [direct five-mark check](../five-mark-orders/FiveMarkOrders.md) proves full exclusions at much larger ordinary orders.

## Positive directions in an exact identity

In a dyadic Laurent identity, the moving marks are \(2^{a_i}t^{s_i}\), where \(a_i>0\) are distinct actual exponents on each side and \(s_i\ne0\) are integral velocities. The fixed ordinary and exceptional sets are \(C,B\). The coefficient for a chosen subset of \(h\) moving marks is \((d)_hW_{d+h}(\text{fixed})\) times their dyadic weight. Suppose all exceptional velocities are positive. Positivity of coefficients forces all nonzero ordinary velocities to be positive as well. Let \(k,j\) be the two moving cardinalities. The constant term gives \(W_1(C)=W_3(B)\). With \(o(N)=N/2^{v_2(N)}\), the top term gives
\[
 o(k!)\,W_{k+1}(C)=o((j+2)!)\,W_{j+3}(B).
\]

For every \(d\ge1\), \(W_d\) is injective on finite sets of positive exponents. Indeed inserting \(2^e\) into a current set \(L\) adds \(d\,2^eW_{d+1}(L)\). All moments are odd. At the first differing bit \(e\), the valuation of the difference of the two moments is exactly \(v_2(d)+e\). Later insertions have strictly larger valuation.

When \(k=j+2\), top injectivity gives \(C=B\), and the unequal nonconstant subset coefficients in \(W_1(B)\) and \(W_3(B)\) force \(C=B=\varnothing\). For empty bases, let \(p\) be the common smallest positive velocity and let \(A_0,B_0\) be the respective sets of actual offsets in the two velocity-\(p\) groups. The degree \(p\) coefficients and the coefficients at top degree minus \(p\), normalized by the respective top coefficients, give
\[
 \sum_{a\in A_0}2^a=3\sum_{b\in B_0}2^b,\qquad
 \frac1k\sum_{a\in A_0}2^{-a}
   =\frac1{j+2}\sum_{b\in B_0}2^{-b}.
\]
The top-minus-\(p\) contributions omit exactly one minimum-velocity mark. In the case \(k=j+2\), uniqueness of the finite dyadic expansion in the second identity identifies \(A_0=B_0\), contradicting the first. Thus **no positive direction has \(k=j+2\)**, with arbitrary fixed bases.

In fact **no nontrivial all-positive direction has empty exceptional base**, at any order. If \(B=\varnothing\), the constant term first forces \(C=\varnothing\). The first identity shows
\[
 1\le \max A_0-\max B_0\le2.
\]
The valuation of each reciprocal sum is minus its largest exponent, since the offsets are distinct. The second identity therefore gives
\[
 \max A_0-\max B_0=v_2(j+2)-v_2(k).
\]
The top odd factorials coincide. The consecutive integers strictly above the smaller of \(k,j+2\) and up to the larger must all be powers of two. Since \(k\ge1\) and \(j+2\ge3\), this forces \(k=j+2\), \(k=j+1\) with \(j+2\) a power of two, or \(k=j+3\) with \(k\) a power of two. The equal case gives zero valuation difference, and the last case gives a negative difference. The middle case leaves only \(j=2,k=3\). The positive two-mark theorem in [TwoCoordinateObstruction.md](TwoCoordinateObstruction.md) rules it out.

A fixed exceptional singleton also precludes every positive direction. Its moment is \(1+3\cdot2^b\). To attain this as \(W_1(C)\) the least ordinary exponent must be \(b\). After that insertion the outstanding difference is \(2^{b+1}\), so the next exponent must be \(b+1\). Its increment \(2^{b+1}(1+2^{b+1})\) already exceeds the difference. Thus the constant term cannot agree.

## Four simultaneous positive exceptional velocities

For \(j=4\), the top equation reads
\[
 o(k!)\,W_{k+1}(C)=45W_7(B).
\]
Since \(W_7(B)\equiv1\bmod7\), one has \(k\le6\). The four positive velocities have at least five distinct subset-sum degrees, so \(k\le1\) is impossible.

* For \(k=2,5\), the left side has strictly lower 3-adic valuation than the right, because \(W_3(C)\equiv W_6(C)\equiv1\bmod3\).
* For \(k=3\), the factor \(W_4(C)\equiv W_1(C)=W_3(B)\equiv1\bmod3\), whereas \(9\mid45\).
* For \(k=4\), \(o(4!)=3\) and \(W_5(C)\equiv1\bmod5\), contradicting the factor 5 on the right.
* For \(k=6\) the two terminal orders match, a case already excluded above.

Together with [ThreeMovingMarks.md](ThreeMovingMarks.md), this excludes all positive directions moving one through four exceptional marks with arbitrary fixed bases. The argument needs only positive directions. Four-mark directions with two positive velocities and two negative velocities are outside this classification.

## Explicit bound for numerical equalities

Write \(t\) for the number of free exceptional marks and \(B\) for the initially fixed exceptional base, with \(t\le4\), or with \(B=\varnothing\) and \(t\le6\). For \(t\ge1\), set
\[
 D=m+t,\quad N=2^m+2^t,\quad
 C_*=\sum_{i=0}^m\binom mi i!+
       \sum_{j=0}^t\binom tj(3)_j W_{3+j}(B),\quad
 K=\lceil\log_2 C_*\rceil,\quad L=(N-1)K.
\]
Every variable exponent of any collision is at most
\[
 \boxed{D^{\lceil D/2\rceil}\max(1,L).}
\]
When \(t=0\) the exceptional moment is fixed; each ordinary bit directly satisfies \(2^a<W_3(B)\) if present.

Expand the equality into \(N\) signed terms, keeping constants on both sides. The exponent of each term is a subset sum in the \(D\) variables, and the sum of absolute integer coefficients is \(C_*\). Order the terms at the actual solution and split at consecutive exponent gaps greater than \(K\). The lower partial sum across such a gap has magnitude at most \(C_*2^h\), with \(h\) its largest exponent, and is divisible by the first power of two above the gap. It must vanish. Each resulting cluster therefore sums to zero and spans at most \(L\) in exponent.

In each cluster fix one anchor term and the offsets of the other exponents from it. This gives integer affine equations \(A x=b\) with entries in \(\{-1,0,1\}\) and \(|b_i|\le L\). Every vector in the kernel preserves all those relative exponents. If the polyhedron \(A x=b,\ x_i\ge1\) were unbounded, its rational recession cone would contain a nonzero nonnegative integral vector after clearing denominators. Holding at the actual solution and moving along this direction yields a Laurent identity, since every cluster simply acquires a common monomial factor. No other zero of the original equation is used. Fixed and moving offsets remain distinct at the original solution.

There must be at least one positive exceptional velocity, since otherwise the exceptional moment stays fixed and a positive ordinary velocity forces growth. With \(t\le4\) all possible positive exceptional counts have just been excluded. When all \(t\le6\) exceptional coordinates are free, a positive count at least five leaves zero or one fixed exceptional marks. Both fixed bases have just been excluded. Thus the polyhedron is bounded. At a vertex, an invertible \(D\)-row system formed from the offset equations and active lower bounds has integral determinant of absolute value at least one. Cramer's rule and Hadamard's inequality bound each numerator by \(D^{D/2}\max(1,L)\), using the Euclidean column bounds \(\sqrt D\) or \(\sqrt D\max(1,L)\). A linear coordinate attains its maximum at a vertex. This proves the displayed integral bound without constructing the clusters.

## Relation to the registered reduction

The original adjacent-support statement and its predecessor are due to [@kamijyojapan](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean). The moment formulation follows @RoaringRagnar, with prior finite triple work by @YizhiJiao and @jknollm. The [stock-accepted reduction source](https://github.com/tharunekam/math-work/blob/a4f2672231e2e32c6cc96c3438062a2762dee9c3/research/math-fleet/workers/w403/adjacent-moments/registered-reduction-budget/reductions/oeis-a359795.R1.H2.R3.H1.R1.lean) retains odd \(m,|T|\), an adjacent pair in \(T\), and the necessary binary-prefix cardinality and product inequality in both remaining hypotheses.

Its H1 is the non-narrow case: there is no \(r\ge1\) with every **index** \(i\in t\) in \([r,2r]\). At order five the displayed bound reduces every fixed \(m\) instance, including H1, to an explicit finite-height decision without anchoring a single index. At larger orders, anchor all except four exceptional marks (for example the smallest \(|T|-4\)); the bound on the four others and all ordinary marks is then explicit. Its H2 is the narrow case with at least five marks and indices \(i,i+1,i+3\in t,\ i+2\notin t\). The same bounds hold on that subcase. The independent [ten-million narrow bound](../leading-term/NarrowTenMillion.md) already excludes order five there for arbitrary odd \(m\). Neither the four-mark argument nor the boxed bound completes H1 or H2 for all orders and all ordinary cardinalities.

The exact replay checks 522,240 first-differing-bit valuations, 16,384 ordinary and 4,860 exceptional coefficient polynomials, and 1,485 numerical four-mark instances against 4,096 ordinary values. It also reproduces the tabulated bounds. [Verifier](verify-four-positive.cjs) · [Results](four-positive-check.json)
