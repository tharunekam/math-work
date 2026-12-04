# The underlying hard unbounded policy itself realizes a triangle

This concerns exactly the X/Y quota policy in [the ordinary graph proof](NONFLAT_WINNING_GAME.md), not every unbounded-defect policy. No added graph edges are needed. Each pair P with parameter k has X skeleton [[4,2],[1,k+2]], Y skeleton [[2],[k+6]], and k is its first right marked leaf value. We construct three physical vertices whose three pair projections satisfy that same restriction.

At each owner, F and S denote first/second incident views and T both, in A=(AB,AC), B=(AB,BC), C=(AC,BC) order. Start with AT, BT, CT. The first B mark is read in AB as its first right leaf; denote its numeric value by u. The first C mark is shared and is the first right leaf of both AC and BC; choose its value v≥u+5, it being an actual future Builder number. Then k_AB=u, k_AC=k_BC=v. Put δ=v−u.

## Exact retained chronology

Write e.g. (BS CS)^4 for four successive BS,CS pairs. The complete common event word is

    (AT BT CT)^2 AT
    (BS CS)^4 BS
    (CT BT AT)^(u+5) CT BT
    (AS CF)^(δ−1) AS CT AT
    (BS CS)^(δ−5) BS.

The per-pair clocks after these five successive lines, in AB,AC,BC order, are:

| End of line | AB | AC | BC |
| --- | ---: | ---: | ---: |
| 1 | 5 | 5 | 4 |
| 2 | 5 | 5 | 13 |
| 3 | 2u+16 | 2u+16 | 2u+25 |
| 4 | 2u+17 (end) | 2v+17 (end) | 2u+26 |
| 5 | 2u+17 (end) | 2v+17 (end) | 2v+17 (end) |

Beginning all even, the displayed order issues each event only when both incident pairs permit that owner. For example line 2 keeps AB and AC waiting at B and C respectively while BC alternates. Line 3 starts on C because AC and BC are odd; the CT,BT,AT cycle adds two to all clocks and returns the same owners. Before line 4 AB and AC are even while BC is odd, so AS and CF run AC alone; CT returns BC to B and AT exhausts both A-first pairs together. In line 5 the terminal AB permits B and the terminal AC permits C, while BC runs to its own final left mark. There is no appeal to time reversal or ignored finish permissions. For δ=5 the final repeated block is empty and the last BS is still legal.

## Actual shared header prescriptions

All root quotas are two in each view, and both marked superblocks are T at all three roots. Each item below describes a physical marked block by its leaf reader word.

| Owner | First superblock | Second superblock |
| --- | --- | --- |
| A | Two common blocks, T^4 and T^2 | Two common blocks, T and T^(u+1) S^δ T |
| B | A common block T² S², then an S-only block S² | An S-only singleton block, then a common block T^(u+6) S^(δ−4) |
| C | One common block T² | One common block S⁴ T^(u+6) F^(δ−1) T S^(δ−5) |

The initial roots, their superblock headers, and all first-superblock leaf headers are independent of u and v. The first two C cuts are in its first block, so its second-superblock leaf header is opened only after v is known. The same is true of A's and B's second-superblock leaf headers. Thus there is no anticipatory choice of a large quota or a reader tag. The local projections are immediate from the table. On A and B every retained leaf is read by the S view, so their physical height words equal X(v). On C the second-to-third retained transition has height 3 and all others have height 1. This also verifies that the crossed 3 in each recovered Y occurs after its first two marked leaves regardless of u,v.

For the pure prescribed policy the physical trees can now be built directly. Upon a currently ready owner's entry to a node, use its prescribed tag plan, choose successive fresh indices and then a fresh common arity large enough to contain every one of them. At each intervening unmarked physical child, build its entire plain subtree with fresh increasing numbers. This includes all physical filler; it never suppresses a mandatory marked child. At a marked leaf use a common fresh numeric value, imposing v≥u+5 at the first C leaf, and send each indicated cut immediately. Every entered node has finite arity and the depth is three, so advancing a finite plain prefix always terminates even if its number of cells is very large. The tables above show that the next retained cut is the next actual prescribed mark in *each* active view. The intermediate index requests are read only by their indicated views and all physical cell values by both. The resulting numeric clocks are increasing globally. Once BC's final mark is reached, finish the common plain physical suffixes in C,B,A order. Hence the three original pairs are genuine successful inside plays of the one policy, not just three flat-profile labels. By the run-recovery argument, their endpoint pairs are G₀ edges. Thus G₀ already contains a triangle.

For a different graph with winning residuals enforcing the same fixed policy, the same argument additionally needs that the quota specifications hold in all strengthened winning residuals and that joint fresh Builder choices lie in the intersections of the finitely many eventual sets. The shared-header, cursor-transfer and plain-finish primitives establish the pertinent local operations; no complete Lean strategy-replay theorem is claimed here. The direct three-vertex construction for the explicitly defined G₀ does not require that broader inference.

The companion constructor `policy_triangle.py` emits this word directly, checks all three clocks and six projected gap words using `verify_profiles`, and independently reconstructs the complete nested header table. Its receipt includes δ=5, strict slack, unequal lengths, and up to k=999. These are implementation checks for the parameterized proof, not proof by enumeration.
