# Exact eleven-point five-clique endpoint (native exhaustive proof)

W67, run w67-712-r47483022840, generation 1. Disjoint scheduled K5^3 work. This is an exhaustive finite proof assembled from previous native finite results and the three executed replays below. It is **not** a Lean-kernel checked endpoint or an explicit limiting density.

Write T(n) for the minimum number of triples meeting every five-set. The earlier checked nine-point lower construction and upper obstruction give T(9)=12. The previous native exact proof gives T(10)=20 (formal registration remains open). The checked computation of the 29-triple witness on eleven vertices gives T(11)≤29. We now exclude T(11)≤28; a smaller cover could be augmented to exactly 28 triples.

## Reducing the possible degrees

Suppose D is a 28-triple cover on eleven vertices. Deleting any vertex leaves at least 20 triples, so all degrees are at most 8. The degree sum is 84. The total deficit from degree 8 is 4, so there are at least seven degree-8 vertices (call them high). Fix one high v. The cover D-v has 20 triples, and its maximum degree is 6, 7, or 8, since its average degree is 6.

* If D-v has a degree-8 vertex w, D-v-w consists of 12 triples. Moreover w also has degree 8 in D and c(v,w)=0. The nine-point core is a Steiner triple system by the previously proved rigidity: degrees are 4 and every pair codegree is 1. For completeness, any STS(9) is the affine plane: fix a triple A; each of its three vertices gives a perfect matching of the other six vertices, the three matchings are pairwise edge-disjoint. The remaining two triples are disjoint because each of the six vertices has degree 2 in the graph of pairs not in the matchings. Thus these two triples partition the six points into B,C and the three matchings partition the edges of K_(3,3). Relabel B,C to make one matching the identity; the others are the two cyclic shifts. This identifies the system with the affine lines in F_3^2 (after relabeling the points of A). The replay below excludes the two size-eight links on this affine core with no v,w triple.
* If D-v has maximum degree 7, delete a degree-7 vertex w to obtain a 13-triple cover on nine points. The earlier complete normalized eight/nine parent enumeration and degree-sorted canonicalization (five_cover_unrestricted_links.py and its receipt) prove that all such parents are isomorphic to the recorded 13-triple representative. The new exhaustive direct enumeration below shows that its cap constraints cannot be hit by seven pairs, even without degree restrictions. Thus no such D-v exists.
* Therefore for **every** high v, D-v is 6-regular. For all u≠v, c(v,u)=deg_D(u)-6. Every vertex has degree at least 6. A degree-6 vertex could not share any triple with a high vertex, so it would have at most three other low vertices available and hence at most choose(3,2)=3 triples, a contradiction. All degrees are 7 or 8. The deficit is 4, giving exactly seven high vertices H and four low vertices L. High-high codegrees are 2, high-low codegrees are 1.

## Affine two-link exclusion

A link from one new vertex on the nine-point core must hit all four-subsets not containing a core triple. There are 54 such caps. The first replay enumerates every eight-pair link: on an unmet cap branch on each of its six pairs; on success pad to the exact budget. A completion must contain at least one pair of every unmet cap. The memo key is the selected pair set, which determines both the uncovered caps and the residual budget. The pruning inequality uses the maximum number of remaining caps hit by any single pair; this times the remaining budget must be at least the number of remaining caps. It is an upper bound, so pruning cannot discard a completion.

Exactly 54 links result, all affine images of a single representative, and every one has a unique degree-4 point. Since the core degree is 4 there, the overall degree ceiling 8 prohibits the second link from using that point. The second link must hit the same 54 four-caps, and must also hit every triple of core vertices not containing a core triple or a first-link pair: these are the five-sets involving both new vertices, because their codegree is zero. No such second eight-pair link exists for **any** of the 54 first links. This replay deliberately ignores every other degree restriction on the second link. Its final search is literal first-unmet-row recursion with no numerical pruning.

## Final high/low matching census

Let x be the number of all-low triples, 0≤x≤4. A low vertex a has degree 7 and codegree 1 with each high vertex. Its link on the other ten vertices has seven edges, seven high endpoints and seven low endpoints; thus the number of its high-high edges equals the number of its low-low edges. The latter is precisely the number of all-low triples containing a. The HHL triples at a form a matching on H because each high-low codegree is 1.

Consequently there are 3x HHL triples. Counting high-low pair incidences gives 14-3x HLL triples; counting high-high pair incidences gives 14-x HHH triples. For a given high vertex h, the low vertices not already matched to it by HHL must be paired by HLL, each exactly once. Therefore their number is even; for zero or two vertices the matching is forced, for four vertices there are precisely three matchings.

Enumerate the low triple family up to permutation (the four possible low triples correspond to their four omitted vertices, so any x-subset is equivalent). At each low vertex enumerate every matching on seven high vertices of the required size. The first matching can be fixed by a permutation of H: all matchings of a given size are isomorphic. Subtract each HHL pair from its high-high codegree capacity of two, rejecting a negative capacity. For every even row, enumerate all allowed HLL matchings for each high vertex. This exhausts every potential mixed triple family without enumerating HHH.

For each mixed family, test all five-sets of two high and three low vertices (they must already contain a triple). For every five-set of three high and two low vertices not containing a mixed triple, force its three high vertices to be a HHH triple. The union of all such forced high triples must have size at most 14-x and each pair must occur at most its remaining capacity. These are necessary, not sufficient, conditions: five-sets with four or five high vertices are not tested, nor are optional HHH triples enumerated. The exact census rejects every mixed family already under this relaxation.

## Executed receipts and immutable bytes

All three sources below were executed locally and read back from the worker branch with the exact Git blob hashes. Python 3.13.5 and g++ (Debian 14.2.0-19) 14.2.0.

* `eleven_five_affine_double.py`, commit f969edfcd3637ac84bffdb1c7b02a64f84d8cc7b, blob 0d5a2ccdd30ba07b917a04ebb3e806fb9b1e6e73, SHA-256 4033039222f60115dbcb1b78d3bade817b7adaa6393ad8faf236451ea17da37a.
  Command `python /tmp/eleven_five_affine_double.py`, exit 0, actual stdout:
```
affine [7, 56, 73, 84, 98, 140, 146, 161, 266, 273, 292, 448] caps 54 links 54 states 28597
positive links 0 terminal calls 6750
orbit size 54 representative masks [9, 65, 258, 132, 24, 40, 72, 48]
```

* `eleven_five_thirteen_seven.cpp`, commit 5f43913e0098990656f378f9c49fec571ff79da8, blob 53dba9af86907e5b0507df82fbdf099f1223d3e5, SHA-256 9ec6b60e5541a66285c909e5a2e1e73caa0efed28c3b987b03d1bb37ef567108.
  Command `g++ -O3 /tmp/check13.cpp -o /tmp/check13 && /tmp/check13`, exit 0, actual stdout:
```
caps 51 subsets 8347680 positive 0
```
This directly tests every choose(36,7) subset. A separate Python pivot search found zero links in 4323 memoized states.

* `eleven_five_lowcore.cpp`, commit c2cd1b3f8365a02b85d373f27085ddc7cc412817, blob bfbfe57672831c6cf4b8a70454b5d981cc0b6e49, SHA-256 24ab7905f4316e21965a0236ade7c63b2ed8d87525dcef1e826cbf1bd0701fea.
  Command `g++ -O3 -std=c++20 /tmp/w67_lowcore.cpp -o /tmp/w67_lowcore && /tmp/w67_lowcore`, exit 0, actual stdout:
```
matchings 1 21 105 105
x 0 matching rows 1 even 1 completions 2187 passed 0
x 1 matching rows 440 even 10 completions 810 passed 0
x 2 matching rows 45107 even 737 completions 3915 passed 0
x 3 matching rows 1054266 even 15840 completions 20736 passed 0
x 4 matching rows 929676 even 48372 completions 52884 passed 0
```
A separate SciPy/HiGHS binary feasibility model with all five-set coverage constraints, prescribed degrees and high-pair codegrees returned infeasible for every x=0..4. It is corroboration only; no solver status is used as an exact proof.

## Consequence and Lean registration

This proves T(11)=29, i.e. ex(11,3,5)=136 at the level of the native exact finite proofs (the earlier T(10)=20 and thirteen-parent census are required premises, both established natively, not fully registered in Lean). The previous 29-triple witness source and checker request remain unchanged. Rounded deletion from 136 gives 33925 at n=64 and limiting upper bound 33925/41664. This is strictly stronger than the previous finite rounded bound but is **not** the exact limiting value. For the root, (4,3) remains open, and the general explicit formula is unproved.

New Lean candidate `FleetHelpers.FiveCoverDoubleTerminal` (commit 404a763c81ac639948998daefca07129f5a4d7dd, blob e8ec72dc3fdd8e798772a6569358bcc088f4460d) reuses the exact hitSearch completeness theorem to certify the strengthened thirteen-parent and representative affine terminal obstructions. `FleetHelpers.ElevenFiveRounded` (commit 62964d6350257985df6dca1233c4fb79d4ada377, blob 865184f4c68cf12f261943852c2c032198bdf41c) proves the density bound conditional on the exact finite registered upper theorem. Both are **unverified candidates**. The earlier pinned terminal prerequisite run 47550624332 and witness run 47555823408 were still queued at the last check. Do not duplicate those builds or overwrite the foreground's current request; stage the new request after the dependent terminal modules have completed, reuse their OLeans, then register the affine first-link census, normalized thirteen-parent transport and final matching census. No root submission or new claim.
