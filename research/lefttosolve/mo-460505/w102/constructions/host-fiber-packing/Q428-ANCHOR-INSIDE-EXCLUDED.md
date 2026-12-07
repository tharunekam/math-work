# The Q=428 (9,1,23,4) profile cannot have its weight-12 anchor inside its signed-support span

## Theorem

In the conditional ternary translation host model, with the histogram and notation of [Q428-SIGNED-SUPPORT-RANK.md](Q428-SIGNED-SUPPORT-RANK.md), the weight-12 anchor p lies outside the six-dimensional signed-support span U=span(A,L,y). This completely excludes the anchor-inside case, not the histogram or the unrestricted existence problem.

The roster reduction and signed-support census in [Q428-ANCHOR-INSIDE.md](Q428-ANCHOR-INSIDE.md) show that all six A-pair hosts lie in U and their pure pairs form a star. All six contain four prescribed marks after the three T completions. There are exactly 1,536 anchored mixed completion triples in the normalized star roster, across 768 signed-support codes. The present argument excludes every one without any further T assignments.

## Fibre collision

For every positive nonanchor short q, there is exactly one anchor host containing p and q. Indeed the 37 anchor hosts cover the other 111 shorts exactly once. Its three-space contains the line through p and q, whose four projective points are p, q, [q+p], [q-p]. The latter two points are nonshorts since the global short set is a cap. They already lie in this anchor host and therefore cannot occur in any residual host.

For any of the six known residual hosts F, let q be any of the seventeen prescribed positive nonanchor marks that is not in F. The preceding observation forces both [q+p] and [q-p] to lie outside F. Equivalently, the projected plane F in V/p must not contain the projected mark q. This condition is stronger than requiring only the projected A-secants to be free of third marks.

Every one of the 1,536 anchored completions violates this necessary condition. In exactly 768, there is one collision (on a mixed host); in the other 768, there are two (one on a pure and one on a mixed host). None of the colliding marks is in A. These are explicit physical projective point membership contradictions, not numerical optimization or a failed sufficient-construction test.

The first implementation checks all known nonshort points in the six planes and all mandatory A-secant endpoints after projection along p, requiring that none coincide with a projected mark. It also enumerates all 113,664 compatible optional extra-mark subsets, but every subset with at most seven T points fails this projection test; the empty subset already fails on every one of the 1,536 anchored rosters. The second implementation independently computes the physical points [q+p] and [q-p] directly, checks their membership in each of the six thirteen-point planes, and checks the resulting collision criterion against the quotient predicate. All 1,536 rosters are excluded, with the exact witness multiplicity histogram above. The second replay needs no optional mark search. Both reuse the exhaustive signed-code enumeration previously independently verified by graph-matrix and hyperbolic splitting methods; the new collision test is checked by distinct physical and quotient predicates.

## Receipts

* [Section-budget replay](verify-q428-anchor-section-budget.js), commit 7be2331f9134e39159249e09d942d3a8e543031e, blob dd505f01baa980630a01b4834f5d5bb68822bfce. Executed successfully, read back byte-for-byte. Its sectionBefore array is [0,0,0,1536,13824,38400,39168,17664,3072], and no sectionProj entry was produced, meaning zero passes.
* [Independent direct-fibre replay](verify-q428-anchor-fibre-collision.js), commit 8a36eae7344bc3bdad296bb2751c31e56f0868b8, blob 8e8051cfe47d4e1ab357836701b1fd71d40a2e04. Executed successfully, read back byte-for-byte. Its collisionHist is {"2,1,1,0":768,"1,0,1,0":768} in order (total,pure,mixed,A-mark witnesses), excluded=1536, no survivor.
* [Initial anchor replay](verify-q428-anchor-inside.js), commit 2e052a0d1a57f82015784919233791a2bbd6c8f2, blob 0508d2947dec820c39153294dcf1714cf8c93a6a. The initial calculation checks the same 91,840 codes, 10,368 caps, 2,560 host-span-compatible codes, 1,792 A-secant-compatible codes, 5,120 mixed completions and 1,536 anchored completions. The earlier necessary-condition upper bound of seven T marks inside U is superseded by the full exclusion.

The only remaining anchor placement for this histogram is p outside U. The 768 codes per star pattern surviving the prior nineteen-mark outside-anchor filter remain necessary-condition objects only. No Lean acceptance or unrestricted root proof is claimed. No signed search range, control lease or other worker scope was changed.
