# Five consecutive signed upper-rank comparisons on the 176 levels 1025–1200

At every modulus n from 1025 through 1200, the original signed S,T distances satisfy

    h[D−5] ≥ h[D−4] ≥ h[D−3] ≥ h[D−2] ≥ h[D−1] ≥ h[D].

The [first four comparisons](primitive-line-join.md) use the exact signed terminal positions and truncated marked distances on a few translates of the translation subgroup. For the fifth, use the same arithmetic oracle with a wider set of primitive vectors. The true lower coefficient h[D−5] is consulted only to cross-check the result after computing the independent lower bound.

Enumerate primitive integral columns v up to sign whose marked Schreier distance from (1,0) is at most six. Breadth-first search under left s,t,t⁻¹ gives exactly 26 columns, with 1,2,4,6,10,16,26 through successive radii 0 to 6. Retain the corresponding integral matrix A_v sending (1,0) to the chosen oriented column. For selected pairs v,w, compute the complete marked-distance vector of A_v t^k A_w⁻¹ through cutoff M=D−5 by the exact primitive-row halfword join. Inversion exchanges the two column directions, and conjugation by diag(1,−1) acts on both. The verifier adds the actual matrix images under these isometries, so the chosen representative of a parabolic coset does not affect a claimed height.

For a nonpure target an exact projective distance fixes the common distance of both signed lifts. Any unmatched target has signed distance at least M+1. At even n, parity of signed distance is available even without its magnitude. The image in SL₂(F₂)≃S₃ is odd exactly when it has trace 0 and is not the identity. Both reductions of S and T are transpositions, so round M+1 upwards to the correct parity before using it as a lower seed. Exact seeds and truncated seeds remain separate. Now propagate bilateral neighbors towards radius D−5 and subtract all strictly higher coefficients of the relevant parity, exactly as in the original [signed propagation proof](parabolic-propagation.md). A second independent bound counts all distinct exact-height seeds at the rank.

The base parabolic and terminal inputs already establish the fifth comparison at 116 levels. Across the remaining 60, 1,209 additional deterministic line joins suffice. The maximum used at one modulus is 100. Three of the largest thresholds are shown below.

| n | Certified lower bound for h[D−5] | h[D−4] | True h[D−5] after checking |
|---:|---:|---:|---:|
| 1029 | 75,588 | 65,566 | 1,022,974 |
| 1151 | 79,828 | 66,370 | 1,324,880 |
| 1169 | 83,452 | 82,414 | 1,682,534 |

The [per-level table](fifth-primitive-line-results.json) gives every threshold, lower bound, chart count, and independently measured coefficient. From the worker directory run:

    node geometry/verify-fifth-primitive-lines.mjs

The first optional argument supplies a different row-fiber packet directory. The second optional argument selects a single modulus, e.g. 1169. The full replay authenticates seven original compressed data packets and recomputes all 1,209 joins. The unrestricted registered unimodality assertion remains open.
