# Sparse halves on all three-pentagon faces of the original Vega graph

Let U be uniform on the thirteen physical vertices, and let P_c be uniform on the five vertices of an original induced pentagon c. For any three pentagons a,b,c and any nonnegative coefficients u,x,y,z summing to one, the weighting

    w = u U + x P_a + y P_b + z P_c

has a real half weighting s of mass 1/2, with 0 <= s_i <= w_i at all thirteen vertices and unordered edge energy at most 1/50. Repeated pentagons and zero coefficients are included. This covers the entire tetrahedron for each triple of distinct pentagons. The result concerns the original thirteen-vertex graph.

## Exact interpolation

For any four capacity corners W_i carrying certified half weightings s_i, define the ordered pairing Q(s_i,s_j) by summing s_i(v)s_j(v') over the ordered adjacent vertex pairs (v,v'). Suppose that every one of the sixteen pairings is at most 1/25. If lambda_i >= 0 and their sum is one, the vector sum_i lambda_i s_i has mass one half and lies coordinatewise below sum_i lambda_i W_i. Expanding Q on both arguments bounds its value by (sum_i lambda_i)^2/25 = 1/25. Symmetry and the absence of loops give unordered energy at most 1/50.

All 66 induced pentagons were recomputed from the registered adjacency rows. Of their 45,760 distinct triples, 45,330 use one affine interpolation between U and the three balanced pentagons. For each of the remaining 430 triples choose the certified pair (a,b) and put M=(P_a+P_b)/2. If x>=y, the four corners are U,P_a,P_c,M with coefficients u,x-y,z,2y. If x<=y use U,P_b,P_c,M with coefficients u,y-x,z,2x. The certificate supplies potentially different half weightings on each side. Existence at the common boundary follows from either side. A triple with repeated pentagons is obtained by setting a coefficient to zero in a tetrahedron with three distinct pentagons.

The complete cover consists of 46,190 tetrahedra and uses 157 distinct bisected pentagon edges. The independent verifier checks 2,401,880 coordinate capacities and 739,040 ordered bilinear bounds on the original graph. Across the pieces there are 484 used half vectors, 1,053 distinct pairs of corners and half vectors, and 5,678 distinct unordered pairs of half vectors. Each half vector has denominator twice the sum of its stored integer coordinates. The denominators are 26 at U, 10 at each pentagon and 20 at each midpoint. Coordinate capacities, mass, every bilinear bound and coverage of every distinct triple are checked with integers. The bound is sharp at a pure balanced induced pentagon, by the previously registered balanced-cycle lower bound.

## Reproduction

Run `node verify_tetrahedra.mjs C00PrimitiveGuard.lean` with the original registered source of SHA-256 680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b. The reader reconstructs the graph and all pentagons directly. Each direct record gives three indices into the sorted pentagon list and four indices into the integer selector table. A split record names the midpoint endpoints and the remaining pentagon together with two quadruples of selectors. The registry contains the hashes and row counts of every slice. This is a mathematical proof and an independently replayed integer certificate. Native integration of this additional three-pentagon theorem is separate from the primary W113 regional assembly.
