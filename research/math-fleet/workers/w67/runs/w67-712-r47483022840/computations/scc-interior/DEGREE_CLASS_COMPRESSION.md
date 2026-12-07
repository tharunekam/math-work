# Compressing the directed-square count to outgoing degree classes

Let A,B be the total weights of a finite positively weighted bipartite tournament, P=AB, and Q the weighted number of alternating directed four-sets (one count per four-set). Partition each side into finitely many groups. Keep each group mass and replace the A→B indicator in each class rectangle by its weighted edge fraction. Define Q_c as P²/4 times the probability of a directed cycle when two independent classes from each side are sampled with probabilities proportional to their masses and all four edge indicators are then sampled independently from their corresponding fractional entries. This last independent sampling rule applies also when two sampled classes coincide.

Write V_A^w=AΣ_{i∈A}p_i(U_i−mean(U|class(i)))², and V_B^w symmetrically, where U is the original outgoing degree in units of mass. Without any support-size or degree restriction,

    8Q ≥ 8Q_c − 2(V_A^w+V_B^w) + 4[(V_A^w)²+(V_B^w)²]/P².

In particular, if every group has constant outgoing degree then Q≥Q_c. Arbitrarily many distinct vertices of the same degree may be compressed this way for the square-count lower bound. The theorem compares square densities. Transferring the original missing-face cover to a fractional matrix is a separate question.

## Signed edge operator

Work on each normalized weighted probability space. Write S=2X−1 for the signed edge, u=E[S|row], v=E[S|column], μ=E S. Let K send a function on columns to its integral against S in a row. On two independent rows and two independent columns, the indicator of either directed-cycle orientation is the sum of the two products of its four required edge signs converted to 0/1 indicators. Expanding and taking expectations yields

    32Q/P² = 1+2μ²−2E u²−2E v²+||K||₄⁴,

where ||K||₄⁴=tr[(KK*)²] is the weighted signed four-edge product. The two diagonal products of signed edges have expectation μ². The four adjacent products give twice each degree moment with a minus sign. The same identity holds for the fractional class matrix because its four edges are conditionally independent.

Let H_A,H_B be the orthogonal projections given by conditional expectation on the two partitions. Decompose K into its four blocks for H and its complement on each side; call the blocks K_11,K_12,K_21,K_22, with block 1 denoting the class projection. The fractional matrix is exactly K_11. The fourth Schatten power of K dominates the sum of the four individual block fourth powers. To see this, write KK* in its two row blocks, discard the squared norms of its off-diagonal blocks, and expand each positive-semidefinite diagonal block as the sum of two Grams. Their cross trace is nonnegative.

Since constants belong to both class spaces, ||K_21||₄⁴ ≥ ||K_21 1||² squared = (E[(u−E[u|class])²])². The K_12 term bounds the analogous column quantity using its adjoint. Put x and y for these respective within-class signed variances. Thus the signed fourth powers differ by at least x²+y². The two degree second moments in the exact formula differ by x and y, while μ is unchanged. Finally x=4V_A^w/P² and y=4V_B^w/P². Multiplying the difference of the signed identities by P²/4 proves the displayed bound.

## Exact replay

Run `node verify_degree_compression.mjs`. It enumerates each orientation on 2×2, 2×3, 3×2, 3×3 and 3×4 supports for three integer-weight choices. It counts actual four-sets, calculates all independent coarse cycle probabilities as rational numbers, and checks three partitions per graph: exact degree, a two-level threshold on each part, and a single group on each part. All divisions in the comparisons use a common integer denominator.
