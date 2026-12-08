# Complete six-circuit exclusion for Q=428 (7,7,17,6)

**Conditional theorem.** In the regular ternary translation host model with weight histogram (7,7,17,6) and weight-12 anchor, all six weight-four universal points are linearly independent. This is not the unrestricted registered MO 460505 theorem. In particular, the independent-six case remains open.

## Reduction to seven perfect matchings

The previous universal-rank and circuit reduction, Q428-UNIVERSAL-RANK-AND-CIRCUIT.md (commit c440c53d02db765e44fa409d6ea5c331e83c7f2e), shows that the only alternative is a rank-five circuit of six universal A points. In that case no triple-A host exists, all fifteen A-pair hosts have precisely two A points and cross U=span(A), and all seven weight-one L points lie outside U. Each L has exactly three residual hosts, and must meet all six A; these hosts therefore give a perfect matching of the six labels. Distinct L have distinct matchings: if two had the same matching, the three different pair hosts would all contain those two distinct L, contrary to the pairwise host intersection rule. A label pair occurs in at most two of the seven matchings, since its host has only two non-A short slots.

There are fifteen perfect matchings of K6. Of the 6435 choices of seven distinct matchings, exactly 1380 have every pair used at most twice. Connect two matchings when they share a pair; they cannot share two distinct pairs (the third would then be forced). There are exactly 960 choices with connected graph and 420 with components of sizes 6 and 1. The Python enumeration independently quotients by all 720 permutations of A, yielding eight representatives and the same counts. The C++ code checks all 1380 labelled choices directly, without any symmetry reduction.

## Exhaustive physical affine-cell test

Orient the six circuit vectors so their sum is zero. Choose a basis of U so that a0,...,a4 are its coordinate vectors and a5=-(a0+...+a4). For an edge joining two L matchings, the two L points are in a common double-A host, whose one-dimensional image modulo U forces their quotient projective directions to coincide. Hence all L in a connected component have the same nonzero quotient direction. Normalize the projective representatives to a common quotient vector z. Choose the lift of z to be the first L in that component, so the normalized U-coordinate of that L is 0. This component-wise normalization need not extend simultaneously to all components: rejecting even one component suffices.

If two L representatives z+r,z+s occur on the pair host e={i,j}, their differences satisfy s-r in D_e={+a_i+a_j,+a_i-a_j,-a_i+a_j,-a_i-a_j}, because its four shorts form a projective quadrangle (all four coefficients in the unique relation nonzero). Conversely every possible connected assignment is included in the four signed choices along each edge of any spanning tree, with the remaining edges tested exactly. Each nontrivial component has six or seven vertices, so there are 4^5 or 4^6 tree assignments per component.

For every pair label e occurring in the component, its host is exactly span(a_i,a_j,z+r), where r is the coordinate of any L assigned to e. Its exterior projective points are the nine-point affine cell C_e=r+span(a_i,a_j) in U, with normalized common quotient z. The four projective points at infinity are fixed. Two of them are A_i,A_j; the other two are nonshort by the cap property. Consequently exactly two of the nine affine points can be short. The following tests are necessary, with no assumptions about the unknown Y,T,p points:

1. Distinct L coordinates are distinct; no difference between two is +/-a_i (collinear with A_i), and no sum of three distinct coordinates is zero (collinear in the common affine fibre in characteristic three).
2. Every known L in C_e must be an assigned L for that label. Otherwise its residual host matching would omit a host that contains it.
3. If labels e and f share an A then their affine cells cannot meet (their hosts already intersect at that A). Any intersection of distinct cells is necessarily a short: nonshorts have unique host ownership. If e and f have disjoint A labels, they may intersect in at most one physical point. The Python test explicitly checks this as well; the C++ required-set bound is a sufficient necessary filter even without that extra rejection.
4. For each e, union its assigned L coordinates with all points in C_e intersecting any other cell in the same component. Every element of this union is a required short of that host. If more than two distinct points are required the host is impossible. If exactly two are required, their difference must lie in D_e, since with A_i,A_j they must form a quadrangle. This includes the possibility of a common unknown short; it does NOT incorrectly treat all unlabelled intersections as nonshorts.

These conditions alone reject every six- or seven-vertex connected component in the exhaustive domain. In particular the earlier local K2,3 normal forms do not extend to the global roster of seven distinct matchings; the complete matching census allows only component partitions (7) and (6,1).

## Independent execution and reproducibility

Python (circuit.py) uses tuple arithmetic for F3^5, recursive perfect matchings, all S6 coordinate relabellings to form eight orbits, a greedy labelled-edge spanning tree, and set intersections. It finds zero survivors at the forced-short test for every nontrivial component; the singleton components do not matter. Its later completion recursion is not needed to prove the exclusion. C++ (independent.cpp) uses little-endian ternary integer arithmetic, direct triples of disjoint graph edges for matchings, all labelled seven-subsets, BFS tree, and scalar cell membership. It checks 4,362,240 assignments with 703,440 relation-consistent assignments and zero remaining after cap and forced-short tests. The two searches agree on the entire combinatorial domain and complete rejection. The C++ executable checks every labelled case independently of the Python symmetry quotient. No floating point or SAT solver is used.

Commands:
    python circuit.py
    g++ -O3 -std=c++17 independent.cpp -o circuit_check
    ./circuit_check

C++ exact stdout:
    feasible 1380 assignments 4362240 relations 703440 relaxed survivors 0
    1,6, total 420 excluded 420
    7, total 960 excluded 960

Python summary:
    reps 8 sets 1380
    TALLY [(('excluded', (1, 6)), 420), (('excluded', (7,)), 960)]

Both final executions exit zero. An earlier deliberately weaker C++ run that omitted cap/distinctness tests did not close the domain; those necessary tests were added before the final run. A stale explanatory comment after the tests in independent.cpp does not affect the execution. The proof uses the final actual cap checks.

Executed SHA256:
    da876fb3050b711be442d301e947bb67a5f1b2d6c821917fe5db778c6389727a  circuit.py
    6c38dae4656bc54eb3ce17920cbf55d05c0434cb6fc45cb95d72df7fc303e32a  independent.cpp
    3d2c0c537c23295f065e4780072021a54ebe75e427c8d14e9291cba5a659700d  independent.log
    2144df83fa384155afe0bbce925682854cc6e9567bf5d28028faf5d9e9a5e829  primary.log

Published exact source Git blobs, independently read back:
    c1388473d6f03b49277f82b616e82429fb00ceda  independent.cpp at ac2bb849c01873b78d85efc8f5c55e4aa4335efa
    a4919f545b14cf2cce559b0e85281bc3c9ad0f6f  circuit.py at e083894b64b51fe9eb3b66cc37867c3b94cc6647

The prior remote W102 head d06de01e9de880a5ad9acc95b713bb77767ad02b already excludes the entire (8,4,20,5) histogram. This result only closes the dependent-six branch of (7,7,17,6). The remaining independent-six case, other weight moments, other host models, and unrestricted registered theorem are not settled by this note.

The central owner remains the matching run at generation 16 with expired lease; guarded renewal 47776755017 is queued, and constructive successor 47651743814 has its fourth job queued after three successful waves. The earlier census 47505631486 and constructive predecessor 47507563874 are successful. No competing registry changes or overlapping signed case reservations are introduced. The current continuation-control README records that third placements 135 and 1178 are fully excluded, with contiguous range 1--1241 closed, superseding the older prompt. Official public problem page still marks MO 460505 open; no authenticated desk write, new Lean kernel verdict, root submission or merge is claimed.
