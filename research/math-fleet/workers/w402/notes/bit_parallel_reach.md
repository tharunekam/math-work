# Bit-parallel graph neighborhoods

The bounded graph has at most 21 vertices. For each vertex, encode its neighbor mask in a 22-bit lane. A frontier mask is replicated into all 21 lanes, then intersected with the adjacency matrix. Each lane now contains a value x between 0 and 2²¹−1. Adding 2²¹−1 to that lane sets its high bit exactly when x is positive. The sum is at most 2²²−2, so there is no carry into the next lane.

After shifting those flags right by 21, a nonempty row k contributes a bit at position 22k. Multiply by the sum of 2^(21j) for j from 0 to 20. A product term has exponent 22k+21j = k+21(k+j). Because k ranges from 0 to 20, distinct pairs (k,j) have different exponents. The 21 bits beginning at position 420 consequently contain exactly the contributions with k+j=20, one per nonempty row. Those bits are the ordinary neighborhood of the frontier. Removing the pivot and repeating yields the original reachability layers. Induction on the depth gives equality at every step.

The independent replay compares the entire 21-bit output with the ordinary per-vertex recurrence at every step on every original graph row. It also compares all possible frontiers on every simple graph of orders 1 through 5. The recorded totals include 71,134 graph rows, 979,612 layer transitions, 19,379,824 vertex comparisons, and 33,866 exhaustive small-graph frontiers. This number of vertex comparisons includes rows whose original closure search did not need to construct any layers.

The implementation uses ordinary natural-number multiplication, arithmetic, shifts, and bitwise operations. The numerical replay is recorded in `checker/bit-reach.json`. The Lean source still requires an actual pinned kernel acceptance and timing.

## Ordered simple paths

The second implementation stores the reachability masks at successive 21-bit offsets. At each search vertex, it intersects the adjacency row with the layer at the remaining depth and removes the visited mask. Clearing the lowest selected bit visits admissible neighbors in the same increasing order as the original filtered list. The base case tests adjacency with the pivot and returns the path in the orientation required by the cycle witness.

Every original graph row was tested at every existing nonneighbor and each available cycle length. Across 2,418,383 paired queries, both implementations returned precisely the same sequence of vertices or both reported failure. The comparison found 818,091 length-eight paths after adding the closing edge and 224,058 length-sixteen paths. These counts include alternative edges and lengths beyond the witnesses used by the finite proof.

The bounded kernel replay checks a small extreme-bit and path-order module first. It then compiles the generic graph kernel and the complete 251-row distance-nine theorem, with the same packed numerical tables and exact mathematical statement as the earlier candidate. The generic reduction and finite theorem receive separate command and axiom receipts.
