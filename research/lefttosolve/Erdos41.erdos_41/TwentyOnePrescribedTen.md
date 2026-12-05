# Exact rank-21 price conditional on the first ten entries

Prescribe the ten ranks [0,6,14,23,47,68,120,252,324,540]. The minimum possible maximum of the one-based ratio $a_i/i^3$ through rank 21 is **5284/4913**. The native replay verifies the 21-term witness and all 1,771 distinct unordered triple sums. GlobalDepthTwentyOneWitness.lean records the corresponding positive theorem, with its kernel receipt pending. The minimum is conditional on these ten initial entries.

For strict improvement, rank $i$ must satisfy $a_i\le\lfloor(5284i^3-1)/4913\rfloor$. The exact ordered-insertion filter maintains the single-, double- and triple-sum bitsets of the existing prefix. A larger new entry $x$ is excluded when $x+A+A$ intersects $3A$ or $2x+A$ intersects $3A$. A collision with three copies of the largest new entry is impossible by strict order. Collisions sharing an occurrence of $x$ cancel to a lower-order collision, and padding with an old vertex places them in the same filters. The source also prunes a subtree whenever too few candidates remain below the final cap even before further insertions.

Every one of the 233 allowed eleventh entries and all 9,755 resulting twelfth-rank subtrees were exhausted. From rank 12 onward the search visited 20,629,544 nodes and found zero cheaper completions. The receipt includes the full per-eleventh-rank accounting. In particular this prefix cannot extend to a 21-term row under the unit cubic cap, even though a 20-term unit-cubic continuation exists.

Run `node verify_twentyone_prescribed_ten.mjs`. The exact lower result here is a native exhaustive computation. The positive Lean witness is separate, and the full search has no pinned-kernel receipt.
