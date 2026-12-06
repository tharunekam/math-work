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
