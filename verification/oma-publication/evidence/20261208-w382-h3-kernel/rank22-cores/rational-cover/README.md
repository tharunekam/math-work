# Weighted interval certificates for the Erdős 142 H3 half-board

Use coordinates 0 through 89. Fix a progression-free choice in positions 0 through 44. Its 23 occupied positions are hypotheses for bounding positions 45 through 89.

A right position is forced absent when it completes a four-term progression with three occupied left positions. Every arithmetic progression of length (n\le 45) and positive step contains at most `caps[n]` occupied positions. Indeed, pulling the choice back to consecutive positions along the progression preserves four-term progression-freeness. Subtract the number of its already occupied left positions. The result bounds the number of occupied surviving right positions along that progression.

For each certified row (j), let (B_j) be this right-position set, (b_j) its upper bound, and (w_j) a nonnegative integer. If each surviving right position lies in rows of total weight at least (D), double counting gives

$$
D |S_{\rm right}|\;\le\;\sum_j w_j|B_j\cap S_{\rm right}|\;\le\;\sum_jw_j b_j.
$$

The resulting integer upper bound is the floor of the last sum divided by (D). The simplex code only finds proposed weights. The independent integer checker reconstructs every physical progression, checks its cap and left sites, and sums the integer weights at every right position. The mathematical upper bound depends only on these checks and the finite interval capacities.

The direct matching calculation uses disjoint or doubly counted pairs forced by occupied left sites. A bipartite matching between two copies of the surviving right positions forbids selecting both endpoints of each edge. Each missing position accounts for at most two matching edges. Dynamic programming over a partition of the right board combines the resulting interval inequalities with known progression-free capacities. Among all 2,892 possible rank-23 left halves this certifies an opposite count at most 17 in 1,062 cases, adding 45 cases beyond the previous prefix-only matching calculation.

The integer linear combination permits overlapping and dilated windows. In `verifyCover`, integer arithmetic alone validates a proposed certificate. The full 2,892-word integer-certificate enumeration is independent of the exact stock H3 proof search.
