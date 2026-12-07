# At least eight full row patterns are necessary on each axis

This result applies to each **entire** 134-square complement, with arbitrary global tile orientations, arbitrary incidences within line patterns, and no fixed near packing.

Let t be the number of distinct sets of tile labels in the 134 unit rows of a solution. Combine equal patterns, writing their positive integral multiplicities in increasing order as a₁,…,aₜ with sum 134. Each aⱼ is at most 40, the longest side of any tile, since every label in pattern j occurs in at least that many rows. Hence t≥4.

For a label k, choose a nonempty subset of the t patterns. Its multiplicities must sum to k or k+1. Its width contributed to every pattern in that subset is respectively k+1 or k. Each pattern must receive total width 134. The verifier exhausts every nondecreasing integer partition of 134 into t parts between 1 and 40, all permitted rotations, and all allowed subset assignments. The capacity and subset-sum prunings compare an exact demand with contributions the remaining labels can attain. Both are necessary conditions. Treating two pattern labels as potentially identical can only enlarge the search.

There are 206, 8,400, 99,446 and 614,268 candidate multiplicity partitions for t=4,5,6,7 respectively. No partition for any inventory gives a complete assignment. Thus every 134-square solution for any of these six inventories must have at least eight distinct complete row patterns and eight distinct complete column patterns. This is a lower bound on the number of patterns. Linear independence of all such patterns has not been assumed.

Run `node replay.mjs` to verify the recorded counts.
