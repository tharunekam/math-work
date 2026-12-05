# The ordered marked path for the Moore degree pair (3,7)

In the W01 genuine single-ball setup use two old disk degrees 3 and 7, the minimal signed occurrences in the filling sphere, and a physical seam edge with distinct sector triangles. Retain the original coarse mesh. Suppose that after choosing an ordinary spanning tree connecting the marked lift corridors, its marked contraction is a path on the 21 marks (unmarked branches may be absorbed). Then the top physical boundary has a full-column unit minor. This is a sufficient condition on the given filling, and does not settle arbitrary branching trees.

As in the (3,5) result at 1960fef333c285f861925888a6af868601be1310, orient the sector rows by disk type so that each marked corridor has weight e_i+e_j, where i is one of the three A-sectors and j one of the seven B-sectors. Their total b has three coordinates equal to seven and seven equal to three. Choose an endpoint and write P_d for the sum of the first d mark weights on the path. Cutting at nested distinct positions produces ordinary connected pieces; unimodular column additions turn the piece weights into the selected prefixes and the global total b. Hence a literal square unit minor of [b,P_i,…,P_j] on distinct sector rows gives an actual upper unit on the ball, after adjoining the ordinary forest rows. All marks incident on a sector count against the indicated row capacity. The search uses every possible order with those capacities, which includes every physically realizable one.

The exact search in MoorePathCuts.cpp (536653c8b7a245ebf7ac1c6ee53d56df990138bc) assigns sector labels in order of first occurrence, independently in A and B. For each new prefix it checks all subsets containing this latest prefix, through four selected cuts, and all row sets of the resulting square. Identical row signatures may be omitted as two equal rows have zero determinant. Bareiss elimination with row swaps gives exact signed determinants. On this input entries are ≤7 and order ≤5; the products in an elimination numerator fit in 64 bits even using Hadamard on the adjacent ≤4 row minors. A unit prunes the entire continuation, so completing the finite exclusion before the depth or node bound is decisive. Compile with g++ -std=c++17 -O2 -Wall -Wextra -Werror MoorePathCuts.cpp -o MoorePathCuts and run ./MoorePathCuts 3 7 12 5 500000. The complete stdout was

    p 3 q 7 max_depth 12 max_order 5 budget 500000
    visits 1970 unresolved_truncations 0 full_avoiding_paths 0 longest_unexcluded_prefix 9
    visits_by_depth 1 1 4 19 53 105 387 432 633 213 122 0 0
    first_unit_by_order 0 0 827 646 70 20
    longest 0,0 0,0 0,0 1,1 1,1 1,1 2,2 0,2 0,2

In every ordered path an actual unit with at most four prefix cuts is already forced by the tenth mark. A separate trial of the (3,5) aggregate subtree-state recurrence on (3,7) reached a bounded 5,667 states before completion and establishes no arbitrary-tree classification. The unrestricted original remains open.
