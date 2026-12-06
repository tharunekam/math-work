# 2,520 disjoint root-generated host pairs cannot both be wholly positive

Conditional W102 geometry, same rank-seven fourteen-residue orbit as K4-CROSS-PAIR-OBSTRUCTION.md. No unrestricted MO 460505 conclusion.

Let T be the positive short support of size 31, M the missing pairs within T, and Z the number of hosted pairs both outside T. The established pair identity gives M+Z=54. For each of the five weight-five shorts, its degree is 16. If h is its number of hosted positive partners, h<=30. Write r_j for its incident hosts with j positive shorts. Then
    2*16-h=2r_1+r_2-r_4>=2.
Summing 2r_1+r_2 over the five weight-five shorts gives at least 10. Each host with one positive short contributes at most two to that sum and consumes three zero-zero pairs; each host with two positive shorts contributes at most two and consumes one zero-zero pair. Other hosts do not contribute. Thus the sum is at most 2Z. Consequently Z>=5 and M<=49.

For any residue-free fixed host U with short quadrangle Q, form the cross-pair conflict graph of K4-CROSS-PAIR-OBSTRUCTION.md, now without the K4 restriction. If Q is wholly positive, its minimum vertex-cover size c(Q) is a lower bound for missing positive pairs between Q and the fourteen residues R. The proof is unchanged: two cross pairs with different Q endpoints cannot have both secants meet at a nonshort and both be hosted.

For two disjoint projective host planes U,V with wholly positive quadrangles Q,T, the missing pairs counted by these two covers are disjoint. The union of their residue-secant labels forces m additional missing residue pairs, also disjoint from the covers. Thus
    M >= c(Q)+c(T)+m.
Because two residue-free hosts exist, m<=M_R<=13. The two host planes have at most five combined incidences with the eight free hyperplanes. Their Q,T and R must form a cap.

## Exact classification and exclusion

Enumerate all root-generated three-spaces: block partitions (4), (3,2), (2,2,2) on the eight frame coordinates, or independently spans of three roots. There are exactly 1050 distinct planes and 7294 eligible short quadrangles. Compute the cross-pair conflict graph and its exact minimum cover for each quadrangle. The maximum cover is 20. Any pair violating M<=49 therefore has cover sum at least 37.

Check all unordered pairs with cover sum at least 37 and at most five combined free-hyperplane incidences: 31710 pairs. Retain disjoint planes, m<=13, and c(Q)+c(T)+m>49: 7308 pairs. The union with R must be a cap. Since the planes are disjoint, a mixed collinear triple can only consist of one point of each quadrangle and one residue. Exactly 2520 labeled pairs survive this cap check, all with m=13 and cover sum 38, hence all require M>=51. They are impossible when all eight Q,T points are positive. The breakdown by root counts is:
    (3,3): 504
    (3,4): 2016
These are new conditional exclusions of the full-positive assignment on the eight specified shorts; the same planes with some zero-weight shorts are NOT excluded by this theorem. No surviving profile or full histogram is removed on that basis.

## Independent exact verification

Python enumerated clique-block partitions, opposite secant labels, and a binary vertex-cover recurrence. JavaScript independently spanned triples of roots, constructed the cross graph by directly comparing all cross secants, and enumerated every subset of each connected component (maximum component size 6). It compared every unordered quadrangle pair, testing the mixed cap condition by direct secant intersections rather than a precomputed conflict mask. Its 8577744 cross comparisons and all 2520 excluded pair records agree exactly with the Python output. The verification output is:
    PLANES 1050 QUADRANGLES 7294 CROSS COMPARISONS 8577744 MAX COMPONENT 6
    COARSE 31710 PRE-CAP 7308 EXCLUDED 2520 BOUND Set(1) { 51 }

Replay files: graph14-4.json, qmissing-roots.py, paircross.py, verify-paircross.mjs, paircross-excluded.json. Python generates qmissing-roots.json and paircross-excluded.json, then JavaScript verifies the complete sorted quadrangle domain and exact excluded records. This is a finite conditional obstruction, not a Lean kernel receipt, an ambient construction, an unrestricted existence proof, or an upstream submission. No constructive interval or other worker claim is changed.
