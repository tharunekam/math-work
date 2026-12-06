# Linear lower bounds after conditional reweighting

For a partition into row blocks B, retain the natural joint probability of their image sets J_B described in row-blocks.md. Given these image sets, draw independent restricted permutations using a reference matrix with positive off-diagonal band values b_d. Write μ_B(J) for a natural one-block marginal and W_d for the expected number of band-d assignments under this new trial distribution. The finite log-sum inequality gives, for positive off-diagonal band labels f(d),
```
log(per A_f / per D)
 ≥ Σ_{B,J} μ_B(J) log(per b[B,J]/per D[B,J]) + Σ_d W_d log(f(d)/b_d).
```
One proof first conditions on the column partitions and applies Jensen, then applies Jensen under the b-weighted restricted permutations to each factor per A_f[B,J]/per b[B,J]. Both the natural and reweighted laws give positive probability precisely to the same restricted support. The inequality holds for an arbitrary dependence among the column sets. Singleton row blocks reduce to the usual expected-count bound.

Choose b to interchange two adjacent labels, leaving the remaining labels in natural order. Let f agree with b before a suffix of untouched labels and permute those suffix labels arbitrarily. If W_d decreases throughout that suffix, the rearrangement inequality makes its log correction nonnegative. A positive first term certifies every such completion simultaneously.

The exact two-row program uses μ_B(J)P=x C with x equal to the natural two-by-two permanent and C its complementary minor. Its bound for the first term uses integer directed logs. The contribution to a weighted band count from a matching inside a block is x C times its b-product divided by the b-block permanent. Round each individual contribution in both directions, and compare the lower endpoint for W_d to the upper endpoint for W_{d+1}. For the singleton residual row these probabilities are ordinary cofactors. Printed occupancy differences and log gains are rounded down in units 10⁻¹².

For order 21 the transposition 5↔6 certifies every one of the 14! permutations of distances 7,…,20 with the smaller distances fixed as stated. Its log gain is at least .005861264682. Across all disjoint families listed at this order, 93,928,268,314 permutations are certified; each has f(1)=1 and therefore lies outside the existing first-band shards 5 through 20. An identity-free family is identified by its smallest moved distance. At every order 21 through 35 the replay lists its qualifying transpositions and free suffixes, totaling 315 families. This does not establish the full order-21 minimum.

Use `node conditional-occupancy.js 21 35` beside block-conditional-jensen.js. The natural transfer is shared at ../../arithmetic/natural-adjoint.js.