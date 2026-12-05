# Pair switching and tetrahedron parity at the triple Ramsey endpoint

Let V be a finite labeled set. Choose a template t on its unordered triples with values in the two-element field F₂. Independently choose one fair bit y_ij for each unordered pair. Color each triple by

    c_ijk = t_ijk + y_ij + y_ik + y_jk  (mod 2).

A single pair affects N−2 triples, and every triple participates in three pair-stars. Define the 4-uniform hypergraph D by its indicator d_ijkl, the sum modulo two of the four t-values on that tetrahedron.

## Exact linear algebra

For any s-set S, s≥3, the map δ₁ from pair bits to triple bits has kernel consisting of the assignments y_ij=b_i+b_j. One implication follows because every b_i is counted twice within a triangle. Conversely, fix a base vertex o and set b_o=0 and b_i=y_oi. Vanishing on each triangle oij forces y_ij=b_i+b_j. There are exactly 2^{s−1} such assignments. Hence rank δ₁=binom(s,2)−s+1=binom(s−1,2).

The parity d_T is unchanged by all pair switches: every pair lies in exactly two faces of a tetrahedron. A constant coloring of triples has even parity on every tetrahedron. Conversely, if d vanishes throughout S, take y_oi=0 and y_ij=t_oij for i,j≠o. This makes every switched triple through o zero. For other triples ijk, the zero parity on oijk states precisely t_ijk+y_ij+y_ik+y_jk=0. Thus S supports a monochromatic switch if and only if D has no edge inside S. Adding 1 to every pair switches a constant-zero triple coloring to constant one. Exactly 2^s assignments to the binom(s,2) local bits produce a monochromatic S. Its probability under the random switches is 2^{1−binom(s−1,2)} if S contains no edge of D, and zero otherwise.

On any 5-set, the five d-values sum to zero because every triangle occurs twice. Conversely any 4-uniform D satisfying that parity condition arises from a triple template: fix o, put t_oij=0, and set t_ijk=d_oijk for triples outside o. Tetrahedra through o have the prescribed parity, and the five-point condition supplies the parity on tetrahedra outside o. This normalization is unique. There are 2^{binom(N−1,3)} distinct D on N points. Restricted to S, a uniform template produces a uniform cocycle with independent normalized coordinates d_oijk for triples outside the basepoint, so the probability that S has no D-edge is 2^{−binom(s−1,3)}. Averaging over the template and switches recovers exactly 2^{1−binom(s,3)}, the ordinary independent triple-coloring probability.

These identities are the coboundary identities and exactness of the full simplex over F₂, here proved directly. Kalai discusses the even-on-every-5-set family and its Turán and extremal-density history in [The Combinatorics of Cocycles and Borsuk’s Problem](https://gilkalai.wordpress.com/2011/06/15/the-combinatorics-of-cocycles-and-borsuks-problem/). Global tetrahedron density by itself does not imply that every s-set contains an odd tetrahedron.

## An obstruction for linear random constructions

Consider any linear subspace W of the 3-cocycles on N vertices, and choose D uniformly in W. For a fixed s-set S, restriction to S is a linear map of rank r_S≤binom(s−1,3). Its kernel has proportion 2^(−r_S). Thus every such ensemble satisfies P[D|S=0]≥2^(−binom(s−1,3)), attained simultaneously for all S when W is the full space. The same conclusion holds if arbitrary independent unbiased bits are first passed through a linear map, because its image is uniformly distributed. Combining with an independent random pair switch shows that a purely linear template cannot lower the ordinary independent-color first moment. An affine coset can exclude zero from particular local restrictions; on the restrictions where zero is feasible, its probability is still 2^(−r_S).

## What a superquadratic certificate would need

Let I_s(D) count s-sets containing no odd tetrahedron. The exact expected number of monochromatic s-sets under random pair switches is I_s(D)·2^{1−binom(s−1,2)}. An integer certificate I_s(D)<2^{binom(s−1,2)−1} therefore guarantees a two-coloring of all triples with no monochromatic s-set.

There is a stronger consequence at the scale sought for Erdős 161(i). Suppose s tends to infinity along a sequence of examples and log₂N/s² tends to infinity. Then 2^{binom(s−1,2)−1}=o(N). Delete the union of one chosen vertex from each of the I_s(D) violating s-sets. The surviving induced 4-graph on N−o(N) points obeys the same five-point parity, and every surviving s-set contains an odd tetrahedron. Every triple representative of that cocycle, for every choice of pair switches, now has no monochromatic s-set.

An explicit sufficient target consists of hypergraphs D_j on N_j labeled points and s_j↑∞ with all of the following properties:

1. Every five points span an even number of edges.
2. Every s_j points span at least one edge.
3. log₂N_j/s_j² tends to infinity.

The basepoint construction gives deterministic colorings and R₃(s_j,s_j)>N_j. Hence log₂R₃(s,s)/s² is unbounded. At uniformity three this separates the zero-density threshold from every positive density. Here the positive-density Θ(sqrt(log n)) law is the Conlon–Fox–Sudakov theorem and the zero threshold is inverse diagonal Ramsey; [Mubayi, Corollary 3](https://arxiv.org/abs/2611.33108) handles all positive densities and the endpoint for uniformities at least four. This is a sufficient construction problem, stronger than merely finding a single coloring that avoids monochromatic s-sets. It does not assert that such a sequence exists.

## Exact small certificates

Compile and run with C++20:

    c++ -std=c++20 -O3 -Wall -Wextra pair_switch_exact.cpp -o pair-switch
    for n in 4 5 6 7; do ./pair-switch "$n"; done

The code enumerates every class in the basepoint normalization by a binary Gray code. It records the complete histogram of I_s for every 4≤s≤N, and one minimizing template. A vertex set is encoded by its bit mask, with vertex 0 the basepoint. Witness masks in the output are the triples assigned t=1; every unlisted triple has t=0. For each (N,s), summing the histogram weighted by I_s gives exactly binom(N,s)·2^{binom(N−1,3)−binom(s−1,3)}, an independent check.

At N=7 the census includes all 1,048,576 cocycles. Exactly 359,880 have I₅=0. Exactly 30 attain the minimum I₄=7. The written witness for I₅=0 is t=1 exactly on triple masks 14,26,28,42,44,50,52,56,70. These small examples verify the implementation and the finite target; they carry no asymptotic extrapolation.
