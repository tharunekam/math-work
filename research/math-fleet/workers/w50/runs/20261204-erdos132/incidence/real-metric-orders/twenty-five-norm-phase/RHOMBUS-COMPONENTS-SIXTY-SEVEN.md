# Seven-hue bank components and full support through 67 sites

**Correction.** See [the eight-chart orientation correction](PAIRED-RHOMBI-ORIENTATION-CORRECTION.md). A valid pair has just six cross lengths. The cardinality conclusions in this historical argument need a replacement proof.

Every pair of diameter rhombi in a bank of seven true lengths has real long-axis angle 60° as unoriented lines, by PAIRED-RHOMBI-THROUGH-SIXTY-SIX.md. In the graph on rhombus digits whose residue edge belongs to that bank, each connected component consequently uses at most three possible long-axis directions. No two different rhombi anywhere in the configuration can have parallel long diagonals: two equal-length parallel diameters with different centers have a cross-endpoint distance strictly exceeding their common length. The centers lie in different residue digits. It follows that each connected component has at most three rhombi.

The same conclusion applies to the union of two such banks. Normalize one bank to h=1 by an F25 similarity. Only the bank h=4 can also have seven hues, as the two banks whose norm square class differs from the long-axis class need at least eight. On the 25 points of the residue field, exhaust all subsets containing zero (translate any nonempty subset), computing connected components of the induced norm-one graph by bitset traversal. The largest subset all of whose components have size at most three has size ten. For the graph with both norms one and four, the maximum is seven. Thus eleven diameter rhombi force at least eight true lengths in **every** bank, and eight diameter rhombi permit at most one seven-hue bank. This improves the earlier count of at least 31 true lengths for eleven rhombi to 32. The hypotheses require each bank to contain a pair of rhombus digits; this holds when the rhombus count exceeds seven, as the independence number of each norm graph is seven.

At full support n=67, t=42. The general multiplicity screen in FULL-SUPPORT-THROUGH-SIXTY-THREE.md leaves eight profiles. The one with a five-site digit and other four-site digits is impossible: its five-site two-distance digit is a regular pentagon, whose odd cycle of diameter edges cannot meet a diameter edge in a separate four-site digit. For the others compare n+1=68 with the sum of the maximum short-edge contributions of the digits (1,3,5 at sizes 2,3,4). All must use just two inner lengths, the larger being the unique rare diameter. With digit multiplicities written in increasing order and superscripts denoting repetitions, the resulting lower bounds on the rhombus count are as follows.

| Nonsingleton sizes | Forced rhombi |
|---|---:|
| 2³,4¹³ |13|
| 2²,3²,4¹² |12|
| 2,3⁴,4¹¹ |11|
| 2,3,4¹³ |12|
| 3⁶,4¹⁰ |10|
| 3³,4¹² |11|
| 4¹⁴ |12|

For the profiles with at least eleven rhombi, 32 abundant cross lengths would require 2,176 cross pairs. Even the profile with the smallest internal edge supply has only 2,133 cross pairs. For the remaining profile, all ten four-site digits are rhombi and the six three-site digits are short equilateral triangles. One bank must have only seven hues and the other three at least eight. Normalize the seven-hue bank to norm one, and translate so that a rhombus digit is zero. Exactly 176 ten-subsets satisfy this anchoring and the necessary component bound. Place the six triangle digits at all binom(15,6) subsets of their complement. For each of the resulting 880,880 placements write w_i=m_i−1. The total cross edges in bank h are 75+6t+Σ_{ij in h}w_iw_j. None of these placements can simultaneously fund 476 edges in norm one and 544 in each other bank. This proves that every full-support configuration with 25≤n≤67 has at least two distances of multiplicity at most n.

Run `node rhombus-bank-components.mjs`. The companion JSON gives both sharp component maxima, witnesses and the last weighted census. This is an ordinary finite proof.
