# Completing many sunflower bags on the original vertices

Fix n≥2. Partition all prescribed top simplices of a registered input among nonempty bags whose ground sets H_i are the unions of their assigned simplices. Assume H_i∩H_j=C for each distinct pair, with |C|≤n−1. There is no condition on old lower faces. The conclusion below allows every original vertex to occur in a prescribed top simplex.

For each bag let P_i be a sufficient number of spare vertices for its prescribed top family, using the [quadratic stable bound](SpareVertexBound.md) or any smaller established budget. Bags known to admit physical completion can take P_i=0. Put P=max P_i. For P>0 take the smallest odd prime p>P and set s_j=2pj+(j² mod p) for 0≤j≤P. If the number b of bags exceeds 2s_P, there is an integral-acyclic n-dimensional extension with full lower skeleton on the **same ground set**, containing all of X. The case P=0 allows any positive number of bags. For fixed n and at most F top simplices per bag, the sufficient bag count is O_n(F⁴), by Bertrand's prime bound.

## Why separate prescriptions can use the stable construction

The old top boundaries of X are independent and generate a primitive subgroup of the integral cycle group of the full (n−1)-skeleton. If a nonzero multiple of an integral cycle is an old boundary, the cycle is supported in X and integral exactness there fills it. Complete these columns to an abstract integral basis. Every assigned subfamily of them is primitive as well. Under the literal chain inclusion, the same independence and saturation hold in the cycle lattice on a bag's own vertices. These are exactly the hypotheses used by [the signed manifold construction](SpareVertices.md). The required spare vertices for a local family may therefore carry top simplices in other bags, whose own local completions will preserve them.

## Borrowing one representative from other bags

Choose a vertex v_i from each petal H_i minus C and number the bags cyclically modulo b. Enlarge H_i by v_(i+s_1), …, v_(i+s_P), obtaining P distinct vertices outside H_i. Distinct translates of the full offset set S={s_0,…,s_P}, which includes 0, meet in at most one index. To see this, equality of two ordered positive differences s_i−s_j and s_h−s_l forces i−j=h−l: in the formula for s_i−s_j the error about 2p(i−j) lies in [−p+1,p−1]. Reduction modulo p shows that the common nonzero index difference times (i+j−h−l) is zero mod p. Since p is odd, equality of both the sum and the difference mod p gives i=h, j=l, with all indices in [0,P]. Negative differences follow by reversal. The strict inequality b>2s_P ensures that two differences equal modulo b are equal as integers. This treats every larger number of bags, without restrictions on the cyclic order.

Thus any two enlarged bags meet in C and at most one additional point. If both borrow from the same petal, they share only its one representative. If one owns the common petal, the borrower still uses only that representative. Choose a local integral n-tree on each enlarged bag using its spare vertices.

## Gluing at the largest allowed core

If C is empty, enlarged bags intersect in at most one vertex, so the [separated-block theorem](GeometricBlockPatching.md) provides a global completion. For nonempty C, fix a global apex a∈C. Each pair of enlarged bags meets in at most n−1 vertices outside a. Their n-subsets avoiding a are therefore disjoint families, including at |C|=n−1.

Use the global integral cone coordinates at a. On one enlarged bag its chosen local tree boundaries form an integral basis on exactly the coordinates indexed by its n-subsets avoiding a and have zero coefficients outside those coordinates. Taking all bags produces independent square unit determinants on disjoint coordinate sets. Add the actual simplex through a for each remaining coordinate, supplying the remaining basis vectors. The complex with these top simplices and full lower skeleton is integral-acyclic and contains X. When P=0, apply these arguments to the original bags directly.

For any fixed n,F, a counterexample having such a sunflower decomposition with at most F prescribed top simplices per bag would have bounded **total vertex count**. The number of bags lies below the displayed threshold; their union has at most (n+1)F times that many vertices. Once the number of vertices outside that union exceeds the stable bound for the resulting bounded total number of top simplices, the full input has a completion. It follows also that sufficiently many disjoint copies of a fixed primitive top family coexist in one tree on their collective original vertices, even when completion on one copy is unknown.

The deterministic program in this directory checks the cyclic allocation through budget 64 at each threshold and at two larger orders. The mathematical proof of the criterion is uniform in P. The unrestricted registered theorem remains open.
