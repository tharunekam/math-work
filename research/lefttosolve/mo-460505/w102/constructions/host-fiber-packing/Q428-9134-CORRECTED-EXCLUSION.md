# Q=428 (9,1,23,4): corrected exhaustive anchor-outside exclusion

**Conditional regular ternary translation host model only, not the registered MO 460505 theorem.** Use the pinned branch files Q428-SIGNED-SUPPORT-RANK.md, Q428-ANCHOR-INSIDE-EXCLUDED.md, Q428-OUTSIDE-TWO-PROJECTIVE-CLASSES.md, Q428-OUTSIDE-AFFINE-ROSTER.md and Q428-OUTSIDE-PHYSICAL-FRONTIER.md at 46f4e363c5f9cb762d9737d9d6cf91d4a29a7659. The anchor-inside branch is already excluded there.

**Correction:** the preceding unpublished local anchor-stage argument assumed exactly one positive nonanchor point per anchor host from equality of the counts of hosts and positive points. This implication is invalid. The new replay permits arbitrary distributions, including several positives on a single anchor host. Its corrected relaxation leaves two cell-zero pair witnesses, then excludes all 194 compatible choices of the next cell. Do not use the earlier local zero-cell exclusion. The residual-only uniform-cell argument is unaffected.

## Exact transport and domains

For the anchor-outside case the two authoritative 19-mark representatives are
    [396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,j]
with j=299,388. The linear map whose columns are (73,27,706,486,157,342) sends them to
    [9,1,3,27,253,263,449,362,374,134,112,94,423,81,473,159,430,274,k]
where k=460,330 respectively. C++ verifies bijectivity on all 729 vectors and the transported six contained host rosters. Local class 0 is published II, local 1 is published I.

Let R=span(A,L,y), U=span(A) of dimensions six and four, S the fixed nineteen positive marks of R, D the four A and five inside T. In coordinates p+r for outside positives, the nine cells of R/U have indices floor(r/81). The six contained hosts own 54 nonshorts and 48 fixed crossing-pair secants own 96 more; let F be their union. All eighteen outside positives have nine compulsory residual neighbours D. A candidate r is nonzero with [r] outside F and S, and its mandatory secant endpoints r±D avoid 0 and ±S (already anchor-owned). Two candidates r,t cannot be negatives, have [r-t] in S, or have one of their mandatory endpoints equal to the other candidate or its negative. If mandatory endpoints collide, the unique host contains both candidates and both indicated D marks. All collision labels must agree on a fixed crossing pair, and the compelled cell must avoid the known anchor-owned points. This defines a necessary pair graph and compelled-host labels.

Two-inside options: for fixed crossing pair a,b enumerate compatible r,t with t-r=±a±b; the quadrangle relation forces affine cell W=r+span(a,b) and direction J=P(span(a,b)). Reject inconsistent compelled labels or cells containing 0, ±S or the negatives of the designated outside positives. One-inside options: three outside positives r,t,u have equal height, so the unique inside mark is [r+t+u], one of three mixed T. Enumerate compatible triples with that sum and no compelled pair, a two-dimensional affine direction avoiding F and S except its mark, and the analogous affine-cell test. Every required real residual host appears. For a residual option H write I for its designated inside and O for its designated outside positives. All other selected outside candidates must be graph adjacent to O, avoid W at u, -u and u±D and have [u] outside J. The resulting allowed set (including O) is good(H). Unique nonshort ownership proves these tests.

## Two per cell, without anchor assumptions

For every four-clique in a cell, exclude collinear triples (affine sum zero) and require four residual slots per chosen point, one per A-neighbour. All those hosts have two inside positives. Distinct chosen options can meet only at common designated positives (affine chart and projective direction separately) and must admit each other's designated outside positives. Distinct two-inside options cannot repeat a fixed pair label. Identical options may fill several slots. These are necessary conditions, even though the search does not require all the other hosts. Remove any domain value that has no compatible support in another slot, then branch on every value of a smallest nonsingleton domain. This exact exhaustion excludes every four-clique. Every cell has at most three positives. Repeat the four-A test on all three-cliques and then impose all nine D-neighbour slots; the three points now fix the entire cell. All are excluded. Hence every cell has at most two positives, and eighteen positives in nine cells force exactly two each. The counts reproduce the earlier independently staged residual-only replay.

## Corrected anchor stage and exact two-cell exhaustion

An anchor host through p and p+r is span(p,W) with W a two-dimensional linear subspace of R containing r. Its direction J=P(W) must avoid F but may intersect S. Include all fixed inside positives I=S∩J, and do not designate any additional outside positives (O empty). Enumerate all W=span(r,v) over projective representatives v, deduplicating. Its allowed set consists of all outside candidates u with u±D disjoint from W. In particular it **allows u in W** and does not reject [u] in J or -u in W. An anchor option serves a slot for u when u belongs to W. It may serve multiple slots. Distinct anchor options meet only at p, so their affine intersection is {0} and directions are disjoint. An anchor and a residual option may share only one designated short: an O(residual) point in W(anchor), or an I intersection, not both. They must satisfy their allowance checks. Reject any anchor containing a pair with a compelled residual host, since distinct hosts cannot share two shorts. For a committed set Y of outside positives, every chosen anchor satisfies |I|+|Y∩W|≤3. Unknown zero-weight shorts remain unconstrained. This deliberately enlarges the domains relative to the earlier incorrect test.

For each candidate pair in cell zero, require all eighteen residual-neighbour slots and two anchor slots. The initial possible set is the common graph neighbours plus the chosen points, restricted to the exact completed cell and good sets of compelled pair hosts. Each chosen option intersects the allowed set with its good set and contributes its designated outside positives to Y. Every cell must have an allowed graph edge containing all commitments there, with at most two commitments. If two are committed remove other candidates in that cell. At most two distinct one-inside hosts can be chosen for any mixed T. The same support removal and full branching is exhaustive; no node cutoff. For each surviving cell-zero pair exhaust every joint graph-compatible pair in cell one and repeat with forty slots on the four points, both cells fixed. All true completions would appear among these assignments.

## Executed results

    g++ -O3 -std=c++17 q428.cpp -o q428
    ./q428

GCC 14.2.0. Exit 0, stdout:

    CELL 0 4 4678 488 0 0
    CELL 0 3 6376 272 80 0
    PAIR 0 246 2 194 0
    CELL 1 4 5870 616 0 0
    CELL 1 3 6850 258 42 0
    PAIR 1 164 0 0 0

CELL columns: class, size, clique count, collinear cases, four-A witnesses, nine-D witnesses. PAIR columns: class, zero-cell pairs, witnesses, two-cell extensions, final witnesses. Stderr lists PAIR-WITNESS 0 37 75 and PAIR-WITNESS 0 42 74. No deferred cases. Exact C++ SHA256 32e5959eb28cfc802b1281792365ea06921c7db5110183a45cb0fe9ebf52c6c2. Stdout including EXIT=0 line SHA256 975ab09f87730058174aeaead8b2668ce5b23bf8cf8099997098e8eec1851d94.

Independent Python bitset and set-domain replay (different pair/triple enumeration and stricter valid total common-short restriction for distinct residual hosts) also exited zero for both classes, returning exactly the same surviving pairs and expanded count, with zero final witnesses. Its executed source SHA256 d7eec3e2b7b42ca654eb8170520a2db44b3a7ae7221617c5a89d45f5a62bd5ce; graph reconstruction SHA256 14538b4e28b2a9641d868114c037eb72752fbf1a8bb70833f72eef120a74a28a. Full stdout with exit lines d890b241e4d17d3926b1b0be1696d61916172d2167230b900b571dcf0ffa95bc and 92522a08f316184b4dad22470c778b993f336155567f1c22af784565d129ee36. Python 3.13.5, NumPy 2.3.5. Its separate source and receipt archive are preserved locally pending follow-up publication.

Consequently the entire conditional (9,1,23,4) histogram is impossible, using the already published anchor-inside exclusion. The unrestricted root is not solved, and no new Lean-kernel acceptance is claimed. The matching central generation 16 is expired, with existing guarded renewal 47776755017 queued; constructive successor wave four also remains queued. No competing lease, signed interval reservation or premature continuation request was introduced.
