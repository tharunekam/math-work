# Linear orientation recovery for a fixed ordering

Let the chosen positive labels be k and let their oblong areas sum to S². For each unordered pair, choose and enforce one horizontal or vertical separation. A relaxed tile has width k+t and height k+1−t with 0≤t≤1.

Its area is k(k+1)+t(1−t). Box containment and the chosen separations imply that the sum of all areas is at most S². The constant terms already sum to S², so every nonnegative excess t(1−t) vanishes. Every feasible orientation parameter is therefore zero or one. Two distinct feasible orientation vectors would have a midpoint contradicting this conclusion.

After orientations are recovered, every edge of either precedence graph has a positive integer length. Feasibility excludes directed cycles. The longest-path origins from a zero source are integer and bounded above by the corresponding origins of every feasible real placement. They preserve all selected separations and remain inside the square.

The implementation generates path inequalities as needed. A horizontal path gives sum(t)≤S−sum(k). A vertical path gives −sum(t)≤S−sum(k+1). It solves the numerical linear feasibility problem, extracts integer orientations and rebuilds both longest-path coordinate lists. A separate cellwise checker validates every retained complete geometric witness.

## Independent controls

The root agent and root-targets agent reviewed the area and extraction argument. The four kernel-checked 350-square inventories provide twelve successful orientation-recovery controls, starting from all-zero, all-one and alternating orientation guesses. Each recovered orientation agrees with its source. Four additional controls move tile 97 into tile 98 before recovering a complete packing.

The sequence-pair evaluator agrees with explicit precedence-graph longest paths on 144 deterministic Fisher–Yates permutation controls with up to 70 labels. Center-derived sequence pairs recover all four complete 350-square controls using the linear program.

## Search receipts

The initial 80,000 ordering moves use four full 69-label overlap states. Their best half-dimension extents remain above 470. Four independent 100,000-move sequence-pair runs and four resumed 300,000-move runs add 1,600,000 moves. The best retained half-dimension extents include 489 by 471 and 481.5 by 481. These searches found no complete 470-square packing.

The sequence receipts preserve both permutations, random seeds and all improvements. The extended engine adds configurable cooling and restart parameters. Its defaults reproduce the original schedule. The input archive binds all four label orders and overlap coordinates. Search failures describe the recorded finite runs.
