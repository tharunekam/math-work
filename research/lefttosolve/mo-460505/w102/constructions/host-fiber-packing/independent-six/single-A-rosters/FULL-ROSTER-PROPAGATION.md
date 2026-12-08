# Full pair-A and single-A roster incidence propagation: six connected survivors

Scope: the 140 connected Y-anchor cases surviving PROPAGATION.md. This remains the conditional regular ternary translation model, Q=428 histogram (7,7,17,6), with six independent universal points. No unrestricted MO 460505 claim.

## Complete necessary roster domains

Retain the known positive set F, candidate T domain C, anchor p, represented pair hosts H and compulsory nonshort ownership relation O from PROOF.md. Every actual residual host containing at least one universal point belongs to one of the following enumerated domains:
- pair label ij: for a represented label take its fixed H_ij; for an unrepresented label enumerate span(A_i,A_j,x) for every x in (F union C) minus A;
- single A_i: enumerate span(A_i,x,y) for distinct x,y in (F union C) minus A, L and the union of represented pair hosts through A_i.

For each plane h require the exact number and identity of universal points (two or one), dimension three, exclusion of p and known anchor endpoints P0, and intersection with every different represented pair host in at most a common short. Missing pair hosts and all single-A hosts contain no L: each L's three residual hosts are already represented by its matching. Every actual host is included since its four shorts form a cap. Enumerate all possible four-short rosters r in h intersect (F union C) containing the prescribed universal point(s), all known F in h, all intersections with represented hosts, and both defining shorts of every compulsory nonshort q in h (as specified by O(q)). Require F union r union {p} to be a cap.

A roster requires the candidate set req=r intersect C. Define its forbidden set forb as the union, restricted to C, of:
1. h minus r;
2. all secant endpoints between distinct points of F union r union {p};
3. every candidate t with an anchor endpoint e(p,t) in h;
4. every candidate t with an endpoint of e(a,t) in h for some universal a, unless both a,t belong to r.
These are necessary because all points of h minus r are nonshorts, shorts form a cap, anchor and residual hosts are distinct, and each nonshort has exactly one host. Drop req intersect forb != empty. Nothing is assumed about other residual hosts or their mutual consistency.

## Monotone mandatory-group propagation

For each of the 15 pair labels, its candidate rosters form a mandatory group. For each universal a and non-A positive x, the candidate rosters containing both a,x form an incidence group. This group is mandatory precisely when x is known or has been forced selected. In any actual solution all pair labels have exactly one host and every selected non-A positive x shares a residual host with each a.

Maintain allowed candidates C' (initially C) and forced candidates B (initially empty). Remove a roster from the live domain if its req is not contained in C' or its forb intersects B. A mandatory group with no live roster is a contradiction. For each mandatory group, force the intersection of the live req sets and delete the intersection of the live forb sets. For a nonmandatory incidence group with no live roster, delete its candidate x. Take all these changes synchronously. Reject if forced candidates are deleted, F union C' has fewer than 37 points, F union B has more than 37, F union B union {p} violates cap, or a represented host cannot have exactly four shorts (forced count >4 or available count <4). Repeat until no change. Induction on rounds preserves every actual solution: for each mandatory group the actual roster is live and its req/forb constraints hold, and every actual selected x has a live roster with every a. No actual selected T is deleted and no unselected T is forced. All contradictions are therefore sound.

## Exact census

The C++ implementation enumerates all admissible pairs or triples of non-A shorts directly, reconstructs all spans with independent trit arithmetic, and builds explicit bitsets by scanning every candidate. The Python implementation enumerates completions of required short rosters and computes forbidden masks using inverse maps of all candidate anchor/universal secants. The independent synchronous fixed-point implementations agree on all 140 exact input identifiers, initial candidate and roster counts, round counts, final candidate and forced counts, and outcomes.

    104 empty mandatory incidence group
     20 forced/deleted candidate conflicts
     10 empty mandatory pair-label group
      6 pass this necessary relaxation
      0 deferred

The final six records (normalized row ID, sorted seven Y labels, anchor p) are:
    1 316 353 449 998 1328 1367 1437 1430
    1 290 433 449 1133 1277 1328 1392 1430
    5 131 395 456 765 884 1158 1447 1301
    5 361 403 440 1003 1157 1352 1447 834
    5 161 366 455 765 889 1208 1392 1301
    5 391 398 466 1003 1208 1357 1391 834

The first two retain 114 candidate points from 119 and 2097 initial rosters. The other four retain 96 from 109 and 1715 rosters. All six have zero individually forced additional T at the fixed point. These are six necessary configurations, not constructions. The earlier 502 connected survivors are now reduced to at most six, even without matching the earlier exact pair-roster survivor identities.

## Verification

SHA-256 of exact executed sources:
    243a9be314cd4aec5cadc9d6725af8ef3354dd5e0ea63e51ac33c4970fcf58c9 full_prop.py
    b6b684a7ae286791a6bbe4b78c6c95edbb53d1793b32664f6fedf75e7c8fbf61 make-full-prop.py
    78959a0d1c7d86d917a746cc49f2880aacd64d1cb7c83fa16d3bbfda1995c44b full-prop-resume.py
    737e6f3a160767bddf026d77622f87cab1215be0580bd761fe20e0bb92bfae0e full_prop.cpp
Scientific C++ output SHA-256:
    4550d6ebe37a7d3e995ed5ef3a794c4cfb3207a1145cde49e7f183e05eef2911 full-prop.log
The first four Python shards timed out after 103 complete records. A deterministic continuation formed the complement of those exact 103 identifiers, split the remaining 37 disjointly, and completed every one. The union is 140 unique records and agrees exactly with C++; no mathematical cutoff remains.

Reproduce after PROPAGATION.md: python make-full-prop.py; g++ -O3 -std=c++17 full_prop.cpp -o full_prop; ./full_prop > full-prop.log 2>full-prop-summary.log. Then run SHARDS=4 SHARD=i python full_prop.py for i=0..3. If a partial shard times out, use full-prop-resume.py on the exact completed logs; compare the complete union of scientific records with C++.

The next step is exact branching in these six domains, retaining every possible selection of T. No registered root checker acceptance or upstream submission is claimed.
