# Canonical missing sites persist after finite tail deletions

Let \(a_1<a_2<\cdots\) be the sequence obtained by always choosing the least viable next site under fixed one-based deadlines \(d_j\). Viability means that the selected prefix admits infinite B₃ continuation within all of those deadlines. Suppose a missing nonnegative integer \(y\) has insertion rank \(r\), so precisely the first \(r-1\) sites are less than \(y<a_r\).

Delete any set of \(t\) original sites at ranks at least r. The enlarged remaining set obtained by also inserting y still fails B₃ whenever
\[
             a_{j+t-1}\le d_j\qquad(j>r).
\]
For \(t=1\) this is just the original pointwise deadline, so no additional growth or monotonicity assumption is needed. For \(t=0\) the left side is the previous rank and is automatic for nondecreasing deadlines.

If the new set were B₃, its increasing enumeration would agree with the canonical sequence through rank r−1, select y at rank r, and obey that deadline since \(y<a_r\). At every later rank j its value is at most \(a_{j+t-1}\), because inserting y shifts the index in the opposite direction to the t deletions. It would then give a viable smaller choice at rank r. Canonical minimality excludes it. The rank bound needs only an infinite selected subsequence of the undeleted points. This is the form proved in CanonicalDeletionPersistence.lean using the actual canonical orbit, eligible-child and viable-tail interfaces. Its skip function avoids a finite list of original indices, including repetitions, with displacement at most the list length.

## Cubic slack and disjoint future supports

Take \(d_j=\lfloor Cj^3\rfloor\), and suppose \(a_j\le c j^3\) for every sufficiently large j, where \(0<c<C\). For every sufficiently late hole at rank r, all deletion sizes
\[
 t\le 1+\left\lfloor r\big((C/c)^{1/3}-1\big)\right\rfloor=:T_r
\]
satisfy the condition. Indeed \((j+t-1)/j\le 1+(t-1)/r\) for j>r and t≥1. The integer \(a_{j+t-1}\) is therefore at most \(\lfloor Cj^3\rfloor\). This permits a number of arbitrary later deletions proportional to the hole's rank, simultaneously for every such choice of sites.

Suppose, in addition, that the first r−1 sites together with y are B₃. Every obstruction to inserting y in the full sequence must now use a later site. After cancellation, some k copies of y equal a difference of old sums with k between one and three and at most \(6-k\le5\) old slots in total. Consider the finite future-site portion of each such witness, consisting of its distinct original sites at ranks at least r. Every such portion is nonempty and has at most five members. No set of at most \(T_r\) future sites meets all these portions: delete those sites, apply persistence, and take a collision in the remaining sequence. Starting with no selected witness, greedily choose a witness avoiding all future sites already used. This produces at least
\[
                   1+\lfloor T_r/5\rfloor
\]
witnesses with pairwise disjoint future-site portions. They may use the same earlier sites. Also, deleting the first \(T_r\) future sites at once gives an obstruction whose later members all occur at ranks at least \(r+T_r\).

A canonical row at a fixed cubic cap therefore has at least one of three properties. Its normalized limsup equals C, its tail is the ordinary greedy increasing extension of some finite prefix, or it has infinitely many locally admissible skipped holes with linearly many tail-disjoint obstruction witnesses. To see the greedy alternative, if only finitely many missing sites can be adjoined to their earlier prefixes, eventually every skipped integer between two successive selected sites already collides with the prefix. The selected next site itself is admissible and is therefore the least admissible larger integer. Conversely an eventually greedy row has no late locally admissible skipped integers. No existence of an unrestricted infinite cubic B₃ counterexample is assumed except when applying this conditional trichotomy.

CanonicalDeletionPersistence.lean supplies proofs for the finite-deletion rank-slack implication and its one-deletion specialization. CanonicalCubicSlack.lean supplies an exact rational-margin version of the cubic arithmetic at integer deadlines. CanonicalFutureWitness.lean recovers a nonempty future support of at most five old slots for each surviving obstruction. CanonicalDisjointObstructions.matched constructs the pairwise-disjoint family for an arbitrary rational margin at integer cubic caps. Their pinned replays are pending. The real-cap implication and the eventually-greedy alternative are proved in this note.
