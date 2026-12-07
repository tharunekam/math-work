# Eighteen positive odd integers contain a dissociated six-set

**Independently verified finite-threshold result.** The analytic reductions and completed computational exclusions imply that every 18 distinct positive odd integers contain six elements with pairwise distinct subset sums. Consequently every 32 distinct positive reals contain such a six-set, and every set of at least 64 distinct reals contains one. The argument is a threshold theorem; unrestricted Erdős 963 asks for a bound at every cardinality.

Suppose an odd set of at least eighteen points has dimension at most five. If its dimension is smaller than five, adjoin an odd integer greater than the sum of every member of the current set. Every relation involving the new point is impossible, so dimension increases by exactly one. Repeat until dimension is five. This preserves oddness, positivity, and size at least eighteen. Normalize by its positive greatest common divisor, which preserves integrality and oddness. Choose a dissociated five-subset D of largest possible sum. Every exterior point is an absolute signed sum on D of odd support, hence of size three or five. Form the rational span W of differences between representations of an exterior point on different triple supports. At rank zero use the fifteen maximum-sum label families. At positive rank use the partition of unsigned triple forms by their restrictions to W⊥ and the necessary exchange inequalities. Four independent repeated-triple normals bound every individual primitive basis entry by 99, completing the final case with a direct finite search.

| Dimension of W | Systems requiring final six-set check | Producer result |
| ---: | ---: | --- |
| 0 | 15 explicit cones | All excluded; separately checked |
| 1 | 185 strictly feasible menus | All excluded; coverage and exclusions independently checked |
| 2 | 121 strictly feasible menus | All excluded; coverage and exclusions independently checked |
| 3 | 6 strictly feasible menus | All excluded; coverage and exclusions independently checked |
| 4 | 72,230 large-enough menus among bases at most 99 | All excluded; separate rank-four search also passed |

Sources and exact definitions appear in [the zero-rank proof](five-span/PROOF.md) and [the other rank arguments](label_spaces.md). The Python reproduction wrapper reproduce_labels.py runs ranks one through three in a fresh directory. A C++20 compiler runs the rank-four check on ordinary 64-bit arithmetic (maximum subset sum below 3000). The earlier conditional height lemmas are not needed for ranks zero through three. The rank-four determinant bound follows directly from the four sparse repeated-triple normals.

For the positive-real corollary, a generic rational evaluation on the rational span gives a positive integer model retaining all ternary zero relations, strict inequalities, and signs, after clearing denominators. Divide by the gcd. If d≤5, the even part has dimension at most four, since a single odd element extends any dissociated set of evens. The established positive bound U4=14 then leaves at least 18 odds among 32 points, contradicting the threshold theorem. For 64 arbitrary reals, the nonzero absolute values number at least 32 and choosing individual signs preserves dissociation. The same argument works for every larger cardinality by restricting to 64 points. [Prior small-dimensional bound and the integer and sign reductions](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

The classification and exact computation address only this finite threshold. An organizer decision, public priority conclusion, or Lean proof of this theorem requires separate evidence.

## Dependency map

| Claim | Direct prerequisites |
| --- | --- |
| Reduction of a hypothetical failure to d(O)=5 | If needed, adjoin sufficiently large odd elements one at a time to raise dimension to five |
| Five-generator labels and exchange bounds | A maximum-cardinality dissociated subset chosen with maximum sum; oddness forces each representation to have odd support |
| Rank-zero exclusion | The ten triangle remainders and at most four central full labels; exact fifteen-family cone proof |
| Rank-one to rank-three exclusions | The 140 ordered normals; equality classes of signed triples; deterministic enumeration of all feasible 13-label selections; exact section-cone certificates |
| Rank-four exclusion | Four independent repeated-triple normals of squared norm at most ten; normalization by the common odd gcd; the finite positive odd basis check up to 99 |
| Eighteen odd values force a dissociated six | The five exhausted cases for dim W |
| Thirty-two positive reals force a dissociated six | Integer realization; global gcd normalization; the even-part dimension drop; U4=14; the eighteen-odd theorem |
| Sixty-four reals force a dissociated six | At least 32 nonzero absolute values; invariance under individual sign changes; the positive-real corollary |

## Independent verification

A second classification generated all signed-triple differences directly, enumerated the equation spaces by rational row reduction, and checked strict order by Fourier–Motzkin elimination. It matched the sets of 140, 3,821 and 19,346 normalized positive flats with no missing or extra rows. Independent chamber enumeration matched every selected signed-form system for ranks one and two. An independent exact rational-interval sweep matched all six rank-three systems. The independent kernel checked all 4,487 nonzero-rank proof states from disjoint subset-sum differences and nonnegative nullspace circuits. The separate rank-zero kernel checked all 3,186 states. A separate finite rank-four verifier found all 8,474 relevant primitive dissociated bases and tested their full signed spans in 1,202,309 search nodes, with no witness. These are ordinary exact computational proofs, without an end-to-end Lean verification of the classification.
