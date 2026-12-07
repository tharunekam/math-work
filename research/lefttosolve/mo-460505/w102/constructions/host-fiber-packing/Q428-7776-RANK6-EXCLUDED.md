# Q=428 (7,7,17,6): rank-six modular support is impossible

Conditional ternary translation host model only; not the registered MO 460505 existence theorem. Dependency: HYPERPLANE-ROSTER-AND-QUOTIENT-CODE.md at W102 commit 46f4e363c5f9cb762d9737d9d6cf91d4a29a7659, section 5.

There are six weight-four A, seven weight-one L, seven weight-two Y, seventeen weight-three T and weight-12 anchor p. In the rank-six case the support R=span(A,L,Y) contains p and no T. The pinned roster proof gives eleven contained residual hosts (none containing p), each having two or three A, exactly two triple-A hosts each with one L, and nine pair-A hosts. Each A lies in four contained hosts; all fifteen A-pairs are used inside R. Every A is a universal residual neighbour on the 37 nonanchor positives.

## Forced roster

Each L lies on three residual hosts and must meet all six A. Any exterior host contains at most one A. Thus at least two of its hosts are contained: one triple-A host and two exterior hosts would cover only five A. An L on neither triple host must have three contained pair hosts forming a perfect matching of K6 with the two triple edge sets deleted. At least five L have this property. If the triples intersect, they share exactly one A, which has only one remaining A-pair. All five or more perfect matchings would require that same pair host, with only two L slots, impossible. The triples are disjoint, so the nine pair hosts form K3,3.

If the L of one triple differs from that of the other, its required second contained host must be a pair host with both A outside the first triple, since A-neighbours cannot repeat. No such edge exists in K3,3. Thus the triple hosts share L0. The six other L correspond to distinct perfect matchings of K3,3: repeated matchings would make distinct hosts share two L. There are exactly six matchings. Each of the nine pair hosts contains its two corresponding L.

## Exact normalization and enumeration

The triple hosts meet exactly in L0, so their span B has dimension five. The A of each triple are independent and with L0 form a quadrangle. Choose signs so L0 is the sum of either triple. Take A=(1,3,9,27,81,229), L0=13 in least-significant-first base-three coordinates; B is the first five coordinates. The six remaining L are labelled by permutations. Their adjacency graph (permutations sharing one matched edge) has nine edges and is connected. Each edge prescribes the A-pair in its four-point host. The quadrangle dependence has all nonzero coefficients, so adjacent L agree up to signs and adding +/-a+/-b for that pair. Therefore all L project to zero in R/B or all project nontrivially.

If exterior, normalize sixth coordinate to one and take the first L=e6 by changing the complement of B. The signed differences on five spanning-tree edges determine all L, with four choices each. Check the remaining four edges, cap property and all eleven host intersections. Python and independent C++ (different spanning trees) find exactly two rosters out of 1024, both satisfying those necessary tests. The Python lexicographic permutation rows are [243,271,481,399,451,327] and [243,299,368,447,389,411].

If interior, exhaust 121 choices of the first projective L in B and four choices per tree edge, orienting each child's representative so its difference from its parent is +/-a+/-b. For the remaining edges allow the signed sum as well as difference. This covers every possible projective orientation. C++ finds 256 relation-compatible assignments of 123904, none a cap; no five-space bound is assumed.

For either exterior roster the eleven hosts occupy exactly 112 projective points (99 distinct nonshorts and 13 shorts). Anchor p is in R but on none of these hosts; 252 projective points remain. For each known short s the other two points [p+s],[p-s] are nonshorts in the anchor host through p and s. Neither can lie on any of the residual hosts. Both implementations exhaust all anchor candidates for both rosters: zero survive.

Consequently this histogram requires rank seven. No claim is made about its rank-seven case, other histograms, or the unrestricted theorem.

## Executed replay

    python rank6_777.py
    g++ -O3 -std=c++17 rank6_independent.cpp -o rank6_independent
    ./rank6_independent

Python 3.13.5 / NumPy 2.3.5, GCC 14.2.0. Python printed COUNTS [1024, 2, 2, 2, 2], and ANCHOR 252 0 [] twice. C++ printed:

    RANK6 0 123904 256 0 0 0 0
    RANK6 1 1024 2 2 2 2 0
    243 271 451 327 399 481
    243 299 389 411 447 368

Both exited zero. SHA256 of executed Python b613c5489b122b0c619d9cbd336f8cc9fbb39fe97e6bac07cb336ef77cf8d910 and C++ 40fc311462cc1e3693519d5cfef8478652c7fe88096daaa808dbd71d5b3cfada. Python stdout with EXIT=0 line 7ce5acc8aefa06888ce94a84f1a98ca987d80b2ca23d6c90ce6ed964f1bd3c9a; C++ stdout eb630318ec21ea86de6dd946c535f5f68cab7af10878288949a5042de2eb10f5.

Central generation 16 expired; existing guarded renewal 47776755017 remains queued as read back, as does constructive wave four of 47651743814. No competing lease or signed interval is introduced. No Lean-kernel acceptance or root submission is claimed.
