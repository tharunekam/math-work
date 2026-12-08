# Fourteen-label sections: complete exclusions of saturated parents 3, 4 and 5

Scope: regular ternary translation model of MO 460505, with line size 3, plane size 27, and a linear automorphism of Jordan type (3,3,1). This does not resolve the unrestricted existence statement. Use CHART-NORMAL-FORM.md, SINGLE-SECTION-CENTRALIZER.md (the six pinned saturated parents), NO-FIFTEEN-LABEL-SECTION.md (all sections have at most fourteen labels) and NO-SATURATED-SECTION.md (the exact hyperplane incidence certificates).

**Result.** A fourteen-label invariant section cannot be a four-deletion subset of parent 3, 4 or 5, up to the commuting linear equivalences used in the saturated-parent catalogue. Along with the earlier exclusion of parent 2, four of the six saturated parents are now retired for four-deletions. Sections not contained in any saturated parent, and parents 0 and 1 except for the interval below, are not excluded here.

## Exact search

The fixed quadrangle is (1,4,10,13) in each of parents 3,4,5. The respective four zero-height masks are
- 3: (2433033,16778368,2687752,67109889)
- 4: (2756641,33562632,2368530,264320)
- 5: (4210720,8389136,950275,2392594).

Enumerate all 3060 choices of four removed labels from each 18-label parent, with no symmetry quotient. Since the resulting section has fourteen labels, no other label of height zero can be selected. The required full short cap contains 36 exterior orbits, hence exactly 22 additional orbits from the 216 nonzero-height candidates. The selected points must satisfy every physical projective collinearity constraint, the chart limit 12, chart-height layer limit 6 and all nine invariant section limits 14. The base points are included when calculating every limit.

The first source generates three physical orbit points by the binomial formula and accumulates forbidden singleton, pair and triple supports by all eligible point pairs and their sums and differences. The second independently iterates the linear action on each seed, and enumerates each of the 99,463 complete projective lines exactly once, including ineligible points. Its forbidden supports come from the four three-point subsets of each line. Both keep only necessary constraints, with reverse vertex order in the second greedy-color clique search. In each search, greedy coloring of the compatible-pair graph bounds remaining clique size; forbidden triples are propagated against already selected vertices; chart, layer and section counters are exact. No node limit is imposed.

For parent 5 the second source also imposes the existing exact 168-hyperplane certificate, using normals listed in NO-SATURATED-SECTION.md, with two unit multiplicities, eighteen triple multiplicities, and all three images under the automorphism. All base points have coefficient <=33, checked directly in every row. Since 168*24>108*33, at least one chosen candidate must contain a point of coefficient >33. Every search leaf is tested for this necessary condition. The cut is also available for parents 0 and 1. No numerical optimization or floating-point arithmetic is used.

## Executed receipts

All listed final commands exited zero, with no deferred cases within the stated intervals. The two graph generators and opposite search orders agree on the exhaustive absence of leaves for parents 3 and 4 and on the min/max candidate counts. Parent 5 is an exact single-implementation exclusion at this checkpoint, pending a separate replay. The exploratory parent-5 search without the incidence cut was stopped before completion; its many raw cap leaves are not geometric solutions and are not used in the exclusion.

| Parent | Half-open deletion index interval | First nodes | Second nodes | Cut-pruned nodes (second) | Leaves (second) | Candidate min/max |
|---|---|---:|---:|---:|---:|---|
|3|[0,3060)|965808|2645593|0|0|108/122|
|4|[0,3060)|1158982|1373188|0|0|108/122|
|5|[0,3060)|not run with cuts|1572613|70453|0|112/128|
|1|[0,50)|not run|135814|2432|0|138/140|

The parent-1 interval [0,50) is counted once; its unbounded whole-parent attempt timed out and supplies no extra coverage. Resume parent 1 from deletion index 50, or independently replay 5, before assigning further cases. Parent 0 is untested at this checkpoint. Deletion indices use the lexicographic four-subsets of the eighteen ascending parent labels, zero-based; the full source asserts exact interval row count.

Compiler: g++ (Debian 14.2.0-19) 14.2.0.

    g++ -O3 -std=c++17 verify-fourteen-parents34-physical.cpp -o physical
    ./physical 3
    ./physical 4
    g++ -O3 -std=c++17 verify-fourteen-all-parents-line-replay.cpp -o replay
    ./replay 3
    ./replay 4
    ./replay 5
    ./replay 1 0 50

First source commit 02b015a1c2f1399673f170c39a6c4e7917b709ac, Git blob 0d524c44c9ec11a1dc233ff61d760e3cf7dc708b, SHA256 013678127ae1a6d32623c176508b9e7a5845fb19deb010886ab291f6463701f9.
Second source commit b52c1031ade2f0dfefe17e7dbbccfd7c9a26579a, Git blob 1ea6daf7bc5b58a95c1d5a9a6bceab7d9b703b1e, SHA256 47ad50535ddeb5da20609afb96d664ecc25bb69d7c1b9193a650727982674a3f.
Both published blobs match the executed local source bytes exactly.

These are finite conditional obstructions, not a Lean-kernel verdict, root proof, upstream submission, or change to the Bose search reservations. The public registered MO 460505 statement was read as open on December 8 UTC. The earlier guarded renewal succeeded and the matching generation 18 was read back, with no legacy lease. A new guarded heartbeat was requested at the earlier substantive rank-one exclusion checkpoint. The constructive successor 48030077918 was still queued at the start of this run; no duplicate was launched.
