# Fixed witnesses for the middle-height Lean checks

The 18,638 middle-height choices at heights 16 through 79 already specify the dimensions, bin and window widths, protection type, and audited source for each exceptional-word upper bound. An independent extraction fixes the remaining numeric gate choice and reproduces the archived SHA-256 of every rational room in order. Its compressed JSON occupies 23,525 bytes. Run `python freeze_gate_witnesses.py` to reconstruct it from the frozen paper artifacts.

|Code|Rows|Direct check|
|---|---:|---|
|F|1,177|Archived fingerprint expression and room charge.|
|Z|6,788|No bad differences and D>2M.|
|G|5,152|The denominator-cleared geometric endpoint-moment inequality used in the finite slab.|
|L|2,254|Physical-span prefix histograms with zero bad differences and a recorded last high block.|
|Q|2,798|The squared moment condition 4bS₂<(W−S₁)², including S₁<W.|
|E|25|The exact first endpoint moment is strictly below W.|
|P|444|One positive integer price multiplier per row. Sum the group chord bounds, add the pair charge and compare directly with 64W.|

The P records contain the actual multiplier. A verifier checks its one inequality. It does not reproduce the optimization that discovered it. For a group with endpoint capacities a≤b, multiplicity R, and known sum S of endpoint upper weights, the price bound is the floor of ((Rb−S)φ(a)+(S−Ra)φ(b))/(b−a). The coincident-endpoint case is Rφ(a). All quantities in this formulation are natural numbers, including the numerator.

The pure arithmetic evaluator tracks the binomial coefficient, Hamming-ball volume and full residual mass in one radius recursion. At step k+1 the new coefficient is the preceding coefficient times (n−k) divided by k+1. The occupancy envelope's triangular number can always be computed by t(t−1)/2. These identities avoid pair enumeration and expanding large binomial coefficients through the two-argument Pascal recursion.

The fixed middle table calls only 868 distinct exact-crossing source pairs (height, width), 1,070 distinct finite-pressure source pairs, and six scalar-tail source pairs, in addition to the deterministic quarter bound. For the finite-pressure carry index i at price p/d, its successors are min(p,i)+d−p and max(i−p,0). One resets to zero or d, and the other continues the rotation i↦(i−p) mod d. At depth j, from either endpoint, all indices lie in {d}∪{(−tp) mod d: 0≤t≤j}, which can be much smaller than all d+1 states. Forward directed rounding and a replay with relaxed literal upper bounds would require a separately verified implementation.

The frozen JSON is an arithmetic witness extraction. It is independent of hypotheses proving the centers' permitted differences and cardinality, the lower corridor rooms, and the soundness of the exceptional-word sources. Public root certification needs all of those components in Lean.

## High-rank slab

The frozen 309,876 stages at heights 80 through 327 fit in 12,021 runs over 248 heights. There are 123,734 deterministic bridge rows and 186,142 separated-mask rows. Each code specifies a loss index in its high bits. Bits 3 through 5 encode zero for a bridge and one through six for a separated width above the bit length of the residual mass. Bits 0 through 2 choose the universal pressure bound or a pinned finite-pressure input. The compressed packet occupies 9,415 bytes and has SHA-256 `a1e8061db0aed79088e503b43cfc1a023bd39d7c94f6971317f7470d5cac212d`.

The extraction in `freeze_slab_witnesses.py` observes the archived runner once, reconstructs its original full receipt and verifies the original trace. The independent replay in `replay_slab_runs.py` reads a single recorded gate per row. It reproduces all 248 rational room totals and trace SHA-256 `9d79f9678c3cdb1eb5c30fa9ed6bd67b099b192f1ad4e5276a98bb13e0caabc1`.

For each fixed radius m, maintain the current binomial coefficient C, Hamming volume V and residual mass M. At dimension s+1 they become C·(s+1)/(s+1−m), 2V−C and 2M−V. The sum of these three quantities costs constant arithmetic per dimension. A buffer of the most recent 37 states supplies each window dimension. In units of 1/(6·2^s), the stage charge is 6·2^(s−c)+6·2^h+j·2^l, where j is 9 for a bridge row and 8 for a separated row. The per-height numerator updates by doubling then adding the stage charge. The independent replay checks these recurrences directly against the older vector and rational arithmetic. The standalone Lean source for the recurrences is currently a draft.
