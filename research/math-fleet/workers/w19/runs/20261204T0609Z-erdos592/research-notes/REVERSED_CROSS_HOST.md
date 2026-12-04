# A direct physical U(p) certificate for every interior p

W19ReverseCrossHostTriangle.triangle proves the U(p) family from the prior HeightThreeGame analysis as reconstructed in frontier/NESTING.md. Its conclusion is an exact triangle for the original winning positive fixed-record inside game. This construction checks the standing turns chronologically and builds three physical owner trees with all six prescribed projections.

Let X contain m positive heights and let |Y|=m−1. Choose 0≤p<m−1 and write X=P++[h]++S++[w] and Y=Q++T++[v], with |P|=|Q|=p and |S|=|T|. Write u=X[0]. The hypotheses have the following literal meanings.

- Every height in S is at most w; w is the last X height.
- Every height in P++[h]++S is at most h, the host X[p].
- Every height in T++[v] is at most u; T++[v] is Y from index p onward.

These are the three U(p) conditions in NESTING.md: adding w to the tail bounded by w is automatic. They allow the inner blocks to be empty and permit equality throughout. The previously checked W19LastHostTriangle.triangle covers p=m−1.

The AB prefix plays p first-only A/B rounds, after which A and B each play a shared pivot. C starts its AC projection and A's host gap receives the AC copy through its penultimate marked A leaf. The maximum of the heights in this AC section is exactly h. At C's shared pivot, C's final AC leaf becomes its first BC leaf. A's final AC gap then receives the remaining AB suffix; its observed maximum is exactly w. B's AC-independent suffix of AB marks lies in its first BC gap. The incoming B move of height u closes that interval, and the third bound ensures its maximum is exactly u. B and C finish the remaining BC rounds. A and B have no unplayed marks when the verified mask sequence ends, C is exhausted, and both incident turns at C have the required final orientation.

W19ReverseCrossHostTurns.ordered proves the standing-turn sequence and exhaustions for arbitrary repetition lengths. W19ReverseCrossHostTriangle.realize returns the three actual trees, the chronological certificate, the two X projections on A, the Y/X projections on B, and the two Y projections on C. W19ReverseCrossHostTriangle.triangle then applies the verified W19GapSchedule.triangle theorem on the actual two physical records. No ordering of numerical Builder values was reversed.

The new family is sufficient. It leaves common profiles that fail all current constructors, nonuniform records, and the complete Erdős 592 classification unresolved. Both new source checks used pinned native Lean 4.33.1; three axiom reports and complete receipts are bound in the accompanying manifest.
