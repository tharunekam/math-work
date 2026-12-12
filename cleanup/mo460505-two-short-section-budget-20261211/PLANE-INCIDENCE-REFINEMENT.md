# Plane-incidence refinement across the common-host range

Conditional on W102's regular ternary translation model and common-host weight-21 section. Original geometry and constructive reservations remain with W102 and prior contributors. Extends PAIR-COUNT-REFINEMENT.md and EQUAL-PROJECTION-OBSTRUCTION.md; no root solve or review.

Let E=87-q, U the number of neither-labelled charts, X the number of one-line pure charts, and m_P the multiplicity of an ordinary projected plane P. As established previously, r(C)=3(b(C)+e(C)) is the ordinary incidence count, b=3 on neither-labelled charts, b<=2 elsewhere, e>=0 and sum e=E. There are 45 indexed ordinary projected planes in PG(4,3).

**Plane incidence lemma.** Write l_P for the number of indexed planes distinct from P as a subspace that meet P in a projective line. Every other indexed plane meets P in one point, and the m_P copies of P meet in 13 points. Summing r over the 13 points of P gives 45+3 l_P+12 m_P. Consequently

    15+l_P+4m_P = sum_{C in P}(b(C)+e(C)) <= 26+U+E.

Thus 4m_P <= 11+U+E, regardless of the bad-chart matrix classification.

**Defect bound.** The previous common-host identities give D_s+D_t=21+E-3U and F_s+F_t=21+3E-3U. Each F_i is a multiple of three and at least E. If both F_i<=6, small-mass rigidity forces D_s=D_t=0 and E divisible by three, hence F_s=F_t=E. It follows that the upper bounds for U at E=0,1,2,3,4,5,6 are respectively 7,4,5,8,6,7,9. For E=0,3,6 simply use D_s+D_t>=0; for E=1,2, a total of at most nine would force both positive F_i<=6, impossible. For E=4,5 a total of at most twelve likewise forces both F_i=6, impossible.

For the global moment use the preceding exact identity

    L+4D = 126+9U+3X+(3/2) sum_C (e(C)^2+2b(C)e(C)-3e(C)).

Here X<=floor((21+E-3U)/2), from the total pure deficit. Since b<=3, the last term is at most (3/2)(E^2+3E). If e has at least two positive entries and E>=2, its sum of squares is at most (E-1)^2+1 (move mass from smaller positive parts to a largest part while retaining two positive entries). The integer expression 9U+3 floor((21+E-3U)/2) increases with U, so inserting the above upper bounds yields:

| q | E | U max | m_P max | L+4D max | D max | D max if residual split |
|---|---:|---:|---:|---:|---:|---:|
|87|0|7|4|189|47|--|
|86|1|4|4|183|45|--|
|85|2|5|4|198|49|48|
|84|3|8|5|225|56|54|
|83|4|6|5|231|57|55|
|82|5|7|5|255|63|60|
|81|6|9|6|288|72|68|

At q=87 retain the stronger earlier matrix bound m_P<=3, D<=45. At q=86 the previously possible size-five class is excluded, and D<=45 improves both prior arithmetic bounds 49 and 46. At q=85 every class has size at most four, and D<=48 for distinct residual charts or <=49 for concentrated residual weight improves 54 and 64. In particular at q=85,86 at least 12 classes by the new lemma alone; retain any stronger previous count from capacity. The q<=84 rows provide necessary bounds without any new matrix enumeration. These are upper bounds, not realizability assertions.

The exact arithmetic verifier at commit 2f4d1d2cf7ddd2e226bb26300baac7e7e6ee00a0 enumerates (E,U,X,F_s,F_t) with the constraints above and independently maximizes the displayed expressions. It is a relaxation, not an enumeration of geometric configurations. This written plane incidence argument does not require an exhaustive finite search. Independent owner review required; the new geometry has not been Lean-formalized.

## Successful repair receipt

Run 48964499485, job 150601132656, completed successfully on 9d8296dad17c2ca8c58dac747f9a3146b553016d. Source TwoResidualProjection.lean blob c61cb52f6409da65491172183c7a9f436dfbc38a matches both the exact run commit and the current branch. Compiler log reports SHA-256 1185e856b3caa96d36440186fa2e24ca72657d7ccc96ead0cd9038b0ef688ce7, Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, exit_code 0. Actual axiom lines for two_chart_excess, one_chart_excess, two_chart_pair_bound, one_chart_pair_bound each report [propext, Classical.choice, Quot.sound]. Artifact 16613260930, 4723 bytes, digest sha256:c5b9b4debf2b96c206570438f8a044bc9a2c452482d967e23e7f5762f9144455. Logs and artifact metadata checked, ZIP not independently extracted. This resolves the previous failed arithmetic proofs, not the geometry or catalog root.

