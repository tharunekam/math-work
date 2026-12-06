# How often a maximum set must obstruct a four-to-five exchange

Let \(A\subseteq[1,N]\) be a maximum-cardinality integer \(B_3\) set. A seed consists of two different unordered four-element subsets with equal sum. Their supports are disjoint, because canceling one common element would give two equal three-term sums. Write \(r\in\mathbb Z^A\) for the difference of their multiplicity vectors.

The interval templates in *AugmentingExchanges.md* apply to every seed. They expose a balanced identity \(v\) of order four, five, or six whose restriction to the eight seed labels is independent of \(r\). Here the order is the number of terms on each side after cancellation. At most five outside labels occur. There is an exact lower bound on the number of seed locations at which this requirement applies, even after prescribing a set of labels to avoid.

## Coverage inside every large subset

Fix any \(X\subseteq A\) with \(s=|X|\), and write \(Q=\binom{s}{4}\). If \(s\ge4\), the four-subset sums lie in an interval of at most \(4N-15\) integer sites, from \(1+2+3+4\) to \(N+(N-1)+(N-2)+(N-3)\). The simpler \(4N-3\) also bounds the number of possible sums. For \(N\ge4\), put \(L=4N-15\). Writing \(q_t\) for the number of four-subsets at each possible sum gives

\[
 \#\{\text{seeds wholly in }X\}
   =\sum_t\binom{q_t}{2}
   \ \ge\ \frac12\left(\frac{Q^2}{L}-Q\right).
\]

This uses only Cauchy–Schwarz. A seed already exists whenever \(Q>L\). For a sequence with \(m=|A|\to\infty\), \(m^3/N\) bounded below and \(s\ge\delta m\) for fixed \(\delta>0\), there are \(\Omega_\delta(m^5)\) such seeds, with the implied constant also depending on the cubic-density lower bound. For every one, a secondary identity must survive the specified four deletions and obstruct an exchange whose five fresh sites lie in the interval. The secondary identity is allowed to use labels of \(A\setminus X\).

## Independent restrictions on fresh seeds

Let \(s_N\) be the largest integer \(s\le m\) with \(\binom{s}{4}\le L\). Whenever more than \(s_N\) unused labels remain, take a new seed on them and take one obstructing identity. Mark all labels of the seed and its obstruction as used and repeat. A step marks at most thirteen labels. It produces two linearly independent relations, even modulo the span of all relations chosen at earlier steps. Indeed those earlier relations vanish on the eight new seed coordinates, whereas the two new restrictions on those coordinates are independent.

This constructs at least \(\lceil(m-s_N)/13\rceil\) successive seed-and-obstruction pairs. A secondary relation can still use labels marked at an earlier step. The statement is independence of the restrictions on successive seeds and does not require the entire supports of the pairs to be disjoint.

For comparison, without any extremality assumption, the span of all simple order-four relations in any interval \(B_3\) set already has dimension at least \(m-s_N\). Choose coordinate vectors of labels forming a basis of the quotient of \(\mathbb Q^A\) by that span. Any equality between sums of two distinct four-subsets of the basis labels gives a disjoint seed relation by \(B_3\), contradicting independence in the quotient. The number of those subset sums cannot exceed \(L\). Thus a bound on total rank, stripped of the support and deletion restrictions, cannot supply the missing coefficient-one inequality.

## The remaining extremal question

The original upper bound follows if all sufficiently large admissible sets of cubic density greater than \(1+\varepsilon\) admit a cardinality-increasing exchange, or if every maximum satisfying the resulting exchange obstructions can be bounded directly. The finite reductions impose local conditions at each seed counted above. They do not yet rule out such maxima.

## Almost every Bose–Chowla seed already obstructs all 290 exchange templates

In the cubic Bose–Chowla construction \(m=q\) and \(N=q^3-1\). The estimate in *BoseExchangeRobustness.md* gives \(O(q)\) exceptional integer sites. At each other site outside \(A\), at least \(cq\) pairwise disjoint five-label subsets of \(A\) obstruct insertion, for an absolute \(c>0\). All but \(O(q^3)\) of the seeds therefore obstruct **every** template of their order in *SeedRankThree.md*, whenever the total number of old labels deleted, including the four designated by the template, is less than \(cq\).

Indeed, by signed uniqueness, a fixed exceptional site \(a+b-d\) with three distinct defining labels determines the unordered positives and the negative. A fixed triple of distinct marks belongs to at most \(O(q^2)\) seeds. If the triple is on one side, choose the fourth mark in at most \(q\) ways. The four-subsets representing its sum are disjoint, so their number is at most \(q/4\). If two marks are on one side and the third on the other, choose the two missing marks of the first side in at most \(\binom q2\) ways. Their full sum and the third fixed mark determine the triple on the opposite side uniquely by \(B_3\). The choices of orientation and fixed pair give only a constant factor. Summing over the exceptional sites proves the estimate.

There are \(\Omega(q^5)\) seeds by the preceding four-subset count. Thus a \(1-O(q^{-2})\) proportion already have the three independent projected relations of *SeedRankThree.md* at cubic density tending to one. This applies to the actual integer representatives in their original interval, with one common exceptional set for all deletions. An argument from these exchanges must distinguish density above one from this explicit family at density one.
