# Connected six-universal configurations: mandatory single-A roster obstruction

Scope: conditional regular ternary translation model with Q=428 histogram (7,7,17,6), anchor weight 12, six independent universal A points, fifteen pair-A hosts each containing exactly two A. This is not a proof of the unrestricted registered MO 460505. Dependencies: ../GRAM-COMPLETION.md at 5ccd8cd8125bed906b7ea373226945dbc794d321 and ../DISCONNECTED-COMPONENT-EXCLUDED.md at b00614fd0d7d0dd19746966c08c1b73755eced78. Scientific input is the full connected, sign-normalized Gram census of 27 rows, 190 complete Y sets, 182 with an anchor, and 932 Y-anchor cases. A reconstruction from the published matching and Gram algorithms gives precisely these counts (1662 support cliques). Disconnected rows are not included.

## Necessary candidate domain

Represent projective points of F3^7 by the minimum of their two nonzero base-three labels, little-endian. Write e(u,v) for the two other projective points of the line through distinct cap points u,v. Let A denote the six fixed coordinate axes, L the seven weight-one points from a connected matching row, Y its seven Gram-factor weight-two points, and p its candidate anchor. For every pair label ij represented in the matching row, let H_ij=span(A_i,A_j,L_s) for its prescribed L. These are distinct residual hosts, each with exactly four shorts. Define F as A union L union Y and every intersection of distinct represented hosts. Every member of F is a known positive short: residual hosts have only positive shorts, and distinct hosts can share only a short. The complement of F among nonanchor positives consists solely of additional T (weight three).

Reject any F union {p} that is not a cap or overfills a fixed host. Mark P0, the union of e(p,x) for x in F; and mark E, the union of e(a,x) for a in A, x in F minus {a}. Each P0 point is an anchor nonshort, whereas E points are residual nonshorts. Mark the ownership relation O(q) consisting of all (a,x) for which q belongs to e(a,x). Reject E intersect F or P0 intersect (F union E union the union of represented hosts). This uses the unique nonshort host and the fact that no residual host is an anchor host.

Construct a relaxed domain C of possible new T points by the following necessary tests:
* t is outside F, p, P0, E, and F union {p,t} is a cap.
* t is outside every already full represented host.
* e(p,t) avoids F, E and every represented host.
* For each a in A, e(a,t) avoids F, p, P0 and e(p,t).
* If q in e(a,t) belongs to a represented host, that host contains both a and t.
* If q in e(a,t) belongs to O(b,x) with a=b, reject (cap). If a differs from b, the common residual host contains both a,b and t,x. When the pair label ab is already represented, require t,x in that exact host. When it is not represented, this test intentionally imposes no additional condition.

All actual new T lie in C. No assertion is made that every point of C, or every subset of C, is realizable.

## Mandatory single-A host test

Fix a universal a for which all five pair-A hosts through a are already represented, and x in F minus A that lies in none of these five hosts. Universality forces a and x to share a residual host. Since a has all five pair hosts fixed and x is on none, that residual host contains exactly one A, namely a. It contains four cap shorts, all in S=F union C, and is their three-dimensional vector span. In particular it occurs among all h=span(a,x,z) for z in S minus {a,x}: cap makes any third short independent of a,x.

For each h require exactly 13 projective points, h intersect A={a}, and p and P0 outside h. Require that h meet each represented pair host in at most one projective point. If they meet, that point must be a short of h (the nonshort owner is unique). Hence every actual roster includes
    R(h) = (h intersect F) union (union of intersections with represented hosts)
           union {b,y : q in h and (b,y) in O(q)}.
The last condition holds because each q is a compulsory residual nonshort with a unique host containing both defining shorts. If R(h) is not contained in h intersect S or has more than four points, reject h. Otherwise enumerate every four-element subset of h intersect S containing R(h), and keep only caps. Any new t in that roster must have e(p,t) disjoint from h and e(b,t) disjoint from h for b in A minus {a}: otherwise the anchor host would be residual or the single-A host would contain another universal point. These conditions are necessary; no condition on unselected new T or simultaneous host feasibility is required. An actual h for a,x is necessarily among the retained rosters. If every h fails, the entire row/Y/p configuration is impossible.

Run this test for every such mandatory known pair (a,x), or stop at its first empty slot. It is valid even when some pair labels elsewhere in the row remain unrepresented, because only universal points with all five labels fixed are used. This is a different necessary obstruction from the prior joint pair-roster/free-T packing: it requires a single-A host, rather than selecting only pair-A hosts.

## Executed independent verification

Regenerate the frozen 932 connected records by sign-normalized matching trees, the full rank-six modular Gram factorization and exact anchor domains. Python reproduces the complete predecessor counts 27 rows, 1662 support cliques, 190 complete and cap-compatible Y sets, 182 anchored sets, and 932 Y-anchor pairs. On those exact records, Python uses literal sets, independently enumerated projected Gram support cliques, and completion of each roster by combinations of the complement of R(h). C++ independently reconstructs pair hosts from matching labels, calculates coordinate addition with integer trits, builds bitsets, and enumerates every four-point subset of h intersect S directly. C++ tests candidate spans in point order until one is found, while Python tests the set of distinct spans. For every record both agree on the exact row ID, Y labels, anchor label, outcome, size of C, and the first empty mandatory (a,x) if any.

    932 total connected records
      2 base rejections
    730 empty mandatory single-A slot
    200 pass this necessary test
      0 deferred

All 932 distinct scientific records agree exactly, not merely totals. A first Python run timed out after 780 records. Four disjoint shards of the finalized Boolean-witness implementation completed the entire census, with the same 932 records as C++. An initial C++ build lacked cstdint; corrected before the successful replay. The 932-case input is the previously proved connected domain, not a new claim of full isomorphism classification.

The previous pair-roster relaxation retained 502 of these same 932 records. Since the new relaxation retains only 200, at least 302 of the preceding 502 are now excluded, regardless of overlap. The intersection of both survivor sets has size at most 200; do not claim that all 200 pass both relaxations without reconciling the exact previous pair-roster outcomes. This reduces the connected frontier by at least 60.1%. Together with the earlier disconnected closure, this is a conditional finite obstruction, not a solution of the registered theorem.

## Source and execution receipt

Final local SHA-256:
    8fd6691a9ffc5c9e4a0954f2fc18f0438ddd7d22ac71edf53250fc21d19e7fa5 connected.py
    65153359e2a9e267119cc2d88c82b1082c4805a7b7a5ba654f963c5ac299a8cc single_roster.py
    ab15614d77bd7ab4b4e67d49a9e5c23342b648e0a973360b8a4a64dfe5e5bbf8 single_replay.cpp
    2d6f07a7f6ae3b4229136eb9219378e157c97fa2326edfd8968ef2b5c2f25c41 connected.json
    031475257aad97dd5f2502f23229d748f2ae2eabbbe4380f3ead08859da62736 connected-input.txt
    353eb1dc693141c264d1b4756ddabebf4d354eaf74c7172faff95dfb87d70ca0 single-replay.log
    a2f84060b63669d1177a3e70d9fda6d8c1f8365cf878a2d0eef6687dd07d941f single-shard-0.log
    a2a1ab2c70e76b3c206cab323315a5f3a2b1f1da6ea52a28bd16202d54e02664 single-shard-1.log
    3ebe5cd474170f974f3208c279791e844000aa44b536954505663e9b265c6f8f single-shard-2.log
    4fe5260f9080b3d42216a02eaa6e70ab2f4a25e4955a092b06746e1331952577 single-shard-3.log

The predecessor Python dependencies are ../disconnected-rank6/domains.py, disconnected.py, rank6.py. Locally executed full source and receipt archive is retained. Source publication/read-back will be reconciled separately.

At this run's initial read the public site labels MO 460505 open. Central control revision 4818, blob 733e417b6bec6e11ecabcbbd1f6ba140147c5595, retains the matching generation-17 owner w102-geometry-continuation, expires 2026-12-08T06:42:52.650508Z. Existing guarded heartbeat 47998353907 remains queued. Legacy revision 1782, blob dc5aaa2767f7e41ea322520ac005380ab502a030, has neither live lease nor publish intent for this target. Constructive run 47651743814 still has three successful waves and fourth queued; census 47505631486 completed successfully. No competing registry write or overlapping search reservation. W124 remains separate. No root checker acceptance, submission or merge is claimed.
