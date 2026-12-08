# Complete exact-eight palette computation, 2026-12-08

Source: f27_eight_maximal.cpp
Local source SHA256: 9872b1aa0f11d8ead0e64d8114a6d98eafc80f516cf9fdc139bb6d7b62fa759d
Local Git blob: 349de217d1ca815294fa2b35cb11747ff8c7143a
Compile: g++ -O3 -march=native -std=c++17 f27_eight_maximal.cpp -o maximal
For each form in 0,1 run ./maximal FORM LO HI with [0,5000), [5000,10000), [10000,15000), [15000,20049).
Field: F3[t]/(t^3-t-1); Q0=xy, Q1=x^2-2y^2. Exactly eight realized nonzero labels, no zero norms on distinct pairs. This is ordinary mathematics plus exact C++ replay, not a Lean receipt or canonical root proof.

Soundness:
1. If exactly eight labels occur and n<=15, a counterexample with <=1 rare label needs at least 7(n+1) edges, but n(n-1)/2 < 7(n+1) for 1<=n<=15. The previously completed <=7 palette result handles fewer labels (with the existing small-cardinality theorem).
2. Palette scaling and Frobenius preserve the norm-pair problem. The split similarity (x,y)->(sx,y) scales by s; the anisotropic norm from F729 to F27 is surjective, hence multiplication scales by any nonzero s. Frobenius is an automorphism and fixes 2. Orbit representatives are disjoint and exhaust all C(26,8)=1,562,275 palettes.
3. At a chosen norm d, three distinct neighbors of one vertex would give a triangle within its norm circle with all inter-neighbor labels in the palette. No such triangle implies degree<=2 in that color, hence <=n edges. If two palette labels pass this test, all exact-eight configurations are covered.
4. Otherwise choose any palette label d with minimum fixed-edge common-neighborhood size. Every exact-eight configuration realizes d. After translation, an isometry maps that edge to (0,v_d): in the split form use (x,y)->(tx,t^-1 y); in the anisotropic form use multiplication by a norm-one element. Both actions are transitive on the relevant nonzero norm circle.
5. The remaining vertices are cliques in the common neighborhood of the fixed edge. A configuration extends to a maximal clique containing that edge. Bron-Kerbosch pivoting with the processed set X lists all maximal cliques, and a proper greedy coloring gives a sound upper bound; pruning is only when total capacity <16. The node cap is explicit; no run hits it. The reported maximum is only among searched maximal cliques, not star-pruned palettes.
6. If a label has at most 16 edges in a maximal clique, it is rare in any subset of size>=16. If each component of that label graph has edges<=vertices, it is a pseudoforest; every induced subgraph also has edges<=vertices. Two such labels are realized by every subset with exactly eight labels. Thus every exact-eight subset is covered without enumerating all subsets of a large maximal clique.
7. Rank-one nonzero norm fibers give at most two neighbors for each label. Physical transfer requires a same-size nonzero-norm residue realization and the pinned rarity-count transport. These are hypotheses, not established here for all real configurations.

Exact stdout (all intervals complete):
COMPLETE form 0 lo 0 hi 5000 weight 389272 nodes 2231 tested 0 unclosed 0 max 0 universallyRare 27 sparseReps 3004 sparseWeight 233935 unfinished 0 unfinishedWeight 0
COMPLETE form 0 lo 5000 hi 10000 weight 389493 nodes 2124 tested 0 unclosed 0 max 0 universallyRare 27 sparseReps 3358 sparseWeight 261495 unfinished 0 unfinishedWeight 0
COMPLETE form 0 lo 10000 hi 15000 weight 390000 nodes 2033 tested 0 unclosed 0 max 0 universallyRare 27 sparseReps 3706 sparseWeight 289068 unfinished 0 unfinishedWeight 0
large 18851 mask 26247693 weight 78 tested 1 unclosed 0 max 27 universallyRare 4
large 19038 mask 2496525 weight 78 tested 1 unclosed 0 max 27 universallyRare 4
COMPLETE form 0 lo 15000 hi 20049 weight 393510 nodes 2977 tested 2 unclosed 0 max 27 universallyRare 4 sparseReps 3141 sparseWeight 244738 unfinished 0 unfinishedWeight 0
COMPLETE form 1 lo 0 hi 5000 weight 389272 nodes 7637 tested 0 unclosed 0 max 0 universallyRare 27 sparseReps 1313 sparseWeight 102362 unfinished 0 unfinishedWeight 0
large 5459 mask 704527 weight 78 tested 1 unclosed 0 max 27 universallyRare 3
COMPLETE form 1 lo 5000 hi 10000 weight 389493 nodes 7682 tested 1 unclosed 0 max 27 universallyRare 3 sparseReps 1744 sparseWeight 136032 unfinished 0 unfinishedWeight 0
COMPLETE form 1 lo 10000 hi 15000 weight 390000 nodes 5955 tested 0 unclosed 0 max 0 universallyRare 27 sparseReps 2172 sparseWeight 169416 unfinished 0 unfinishedWeight 0
large 15134 mask 111363 weight 26 tested 1 unclosed 0 max 27 universallyRare 3
large 15898 mask 6292253 weight 78 tested 1 unclosed 0 max 27 universallyRare 4
large 17483 mask 18892877 weight 78 tested 1 unclosed 0 max 27 universallyRare 4
COMPLETE form 1 lo 15000 hi 20049 weight 393510 nodes 5479 tested 3 unclosed 0 max 27 universallyRare 3 sparseReps 2792 sparseWeight 217672 unfinished 0 unfinishedWeight 0

SHA256 of stdout files:
0 0 d89531261237675ba4a1c22ae19749aaddcd1359ec0fa47752683331a2bb65fe
0 5000 b58b2642af806b3ac061b83830639adc775c2a77eb8d4206a6fbd2844a1b3865
0 10000 78c735c1f29371afc67f52e455fed5e66fbadad258970b8406182b9115822eaa
0 15000 994935d54cf151857d511f10da08d4b0922c30477f097473581ef5fd48e138ab
1 0 905bda9960919c3b7a5f5a8ab73c2b7aacef4691a60a30e1cecb900a7a9db90c
1 5000 a2071cd846cdb043390fed632f725d7ce4e93bafca14af4d4c2782c3a56cda55
1 10000 6381ca46f401914767631f3320c9228173558fc6631d9849733edc6a5aa1e295
1 15000 5510d8c1734bca17d910b56b61a11b8100af0a2434233cefb3281a6ad987932c

Totals: each form 20,049 representatives, weight 1,562,275, zero unclosed, zero unfinished. Split: 13,209 star-pruned representatives, 9,365 search nodes, 2 large maximal cliques. Anisotropic: 8,021 star-pruned representatives, 26,753 nodes, 4 large maximal cliques. The six exceptional representatives (weighted 156 split and 260 anisotropic) each have one 27-site maximal clique after fixed-edge normalization and at least three universally rare palette labels. No global maximum claim for star-pruned palettes. Previous exhaustive subset attempts hit budgets at these six representatives; they are superseded by this complete maximal-clique argument. A kernel-verified realization and finite-certificate transfer is still required.
