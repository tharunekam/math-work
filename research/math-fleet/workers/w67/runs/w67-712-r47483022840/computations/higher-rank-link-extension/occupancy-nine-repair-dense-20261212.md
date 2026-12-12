# Denser nine-repair template (December 12, 2026)

Scope: W67 lower strand, restricted deterministic omitted-pair model. No unrestricted optimum or global catalogue record claim.

For q=k+2, a complement block of size at most q-r defines (by taking an arbitrary r-subset of its complement) one missing distinct-label r-set. If every pair of labels lies in some complement block, each distinct-label k-parent contains a missing r-set. Mixed repeated-label parents already have a missing repeated-label child. Thus any t such blocks give the recursive lower bound r!*(binom(q,r)-t)/(q^r-q), as in the earlier worker construction (when q>=k+2 and q=k+2 here).

Use nine coordinates and the following bitmasks for label membership in complement blocks, with multiplicities:
[[308,2],[394,2],[196,1],[7,1],[82,1],[105,2],[145,1]].
Every two masks have nonzero intersection, and each of the nine coordinates occurs exactly four times across ten labels. Therefore at q=10a, r=6a there are at most nine repairs, for all a>=1. This improves the previous 17-label rank-10 nine-repair construction's asymptotic label/rank ratio from 17/10 to 5/3. It does not establish that eight are impossible.

For r=6a+b (0<=b<6), concatenate a full copies and a submultiset with the residual cost g(b)=[0,3,4,6,7,9]. All cross-copy intersections remain nonempty. The largest complement degree is at most q-r; choose any r-subset of the complement, preserving coverage. Extra labels can be given any existing mask, keeping the same r-subsets unchanged, hence q>=10a+g(b) suffices whenever q=k+2>=r+3. For the residual costs, exhaustive enumeration of submultisets proves minima *within this template* only.

At (k,r)=(8,6), the recursive certificate is 1608/11111. The flat template is improved by recursively filling monochromatic fibres; mixed parents with repeated labels have a mixed repeated-label r-child (r>=3), and distinct-label parents are covered by a repair. No global density record claim.

The mask roster was found by heuristic LP search, then verified with exact integer checks. Replay independently tests all masks, residual minima, ranks 3..300, physical label pairs, and the comparison to the preceding nine-repair template. Receipt: {"maskPairs":49,"submultisets":432,"residualCosts":[0,3,4,6,7,9,10],"residualWitnesses":[[0,0,0,0,0,0,0],[0,0,0,0,1,1,1],[0,0,1,1,1,0,1],[0,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,2,1,1,1,2,1],[2,2,1,1,1,2,1]],"rankChecks":298,"physicalPairChecks":12574791,"strictFibreGains":285,"example":{"k":8,"r":6,"numerator":"1608","denominator":"11111"}}.
