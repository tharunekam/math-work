# The preceding signed sphere for opposite terminal distance through 52

For every modulus n≥1341, if two opposite terminal split sites have projective right distance at most **52**, the preceding sphere in the original signed Cayley graph has at least **348** physical matrices. This bound is sharp at n=1822. In particular, a failure of the last comparison with at most 348 terminal matrices has opposite split separation at least 53.

A split occurs at −T^k with the positive translation shorter and the negative one at the full diameter D. The previous cusp bound gives 0<k≤93n/200 and D is k+1 or k+2. The volume bound excludes k≤26. The only opposite gap exponents are 2k and 2k±1 up to sign and reduction. Every possible absolute cyclic exponent exceeds 52. Indeed 2k−1≥53 and the complementary residue is at least 7n/100−1. No integral pure translation can realize that large an exponent in at most 52 letters.

Split a word at its midpoint. The two radius-26 integral balls must contain distinct primitive bottom rows equal modulo n up to sign. Their coordinate height is 2,084, so no n>4,168 can occur. For each normalized row match compute the absolute translation exponent from the two top rows and retain the least total length. Six disjoint modulus intervals cover the complete range. The following counts concern distinct modulus/exponent pairs.

| Screening step | Pairs |
| --- | ---: |
| Large translation residues reached through 52 | 1,066,326 |
| Candidate split exponents whose opposite gap can be reached | 1,236,799 |
| Excluded by integral ball volume | 17,113 |
| Excluded immediately by an exact mixed spelling no longer than k | 897,020 |
| Excluded by a strictly shorter explicit Euclidean-frame word | 305,873 |
| Excluded by an equal-length Euclidean-frame word carrying a rotation | 1,655 |
| Remaining after these tests | 15,138 |

For each candidate and each possible D, retain lower and upper bounds on all signed circle distances. If the mixed distance was unseen at cap L, its true value is at least L+1. For the exponent e≥0 the positive and negative true distances are the respective minima of the mixed distance with e and e+2. Thus an unseen residue still gives a certified lower bound, and sometimes an exact distance. Attach the actual multiplicity of e in the cyclic group. An exponent beyond D excludes the proposed diameter directly.

Write T and P for the original terminal and preceding populations. Besides the cyclic lower counts for T and P, keep a lower bound for their sum. A circle element known only to have distance at least D−1 contributes to this sum under the candidate diameter. Each nonzero negative translation known at D contributes four distinct off-circle predecessors, from both central lifts of left and right rotation. The split hypothesis itself fixes the negative heights at ±k even when they exceed the truncation cap. These give valid lower bounds on P and P+T. They suffice to prune a candidate for a comparison failure at T≤m whenever T>m, P≥m or P+T≥2m, using the respective certified lower quantities.

At caps 52, 54 and 56 the screens resolve 967 candidates by mixed spellings, 13,488 by signed diameter witnesses and 683 by populations. Recompute **all 683 population cases** through radius 56, ignoring their previous size exclusions. This radius covers every proposed diameter among them. Another 638 have a longer signed circle element than their proposed diameter. The 45 surviving exponent candidates lie at 42 moduli. Pair only compatible exponents for their common proposed diameter and test their sums by the independent radius-26 midpoint traversal. Five more moduli have no opposite distance at most 52, leaving 37 possible levels.

Every surviving exact circle record except n=1822 already proves P≥348. At 1822 the exact original signed sphere census gives P=348 and T=20, with opposite distance 50. This proves both the unrestricted lower bound for the 52-step condition and its attainment. The 37 levels are a necessary candidate list. The separate full classification through distance 50 has eight actual levels.

Run `node verify-all-opposite-split-bounds-52.cjs` to verify the interval coverage, every pruning reason, both stages of exact circle refinement, and the sharp minimum. Add `--replay` to regenerate every original integral and modular distance calculation. The exact 42-level split-exponent packet also records the 53 sentinel for a distance beyond the cap.
