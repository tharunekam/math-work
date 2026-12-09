# Review of five-contact equality and minimum-neighbor uniqueness

The review concerns the ten eleven-edge trees 747, 748, 752, 753, 755, 756, 760, 768, 769, and 774. The ambient hypothesis is a nineteen-site planar board with nine distinct distances and at most one rare distance. Its complete diameter-endpoint set has twelve sites and cover number at least six. Write D>L for the two largest distances and H for the number of old distance-L pairs.

The cap and charging review at 121e0641ae17386bf1da6f24b5e0c46246a8290d establishes H≥5 for these ten trees. This continuation checks the consequences of H=5 and the corresponding domain restriction in d6cac516a919c01fee1db3410f47f7651ed666f6.

## Equality in the outside count

There are seven outsiders. Let C be the two-contact outsiders whose contact pair has a common diameter mate, A the other two-contact outsiders, and B the outsiders with at most one old contact. The cap census and observer uniqueness give |A|≤2. Each vertex of C is isolated in the outsider distance-L graph. Every outsider neighbor of A has outsider degree one.

The outside contribution is at most 14+floor(|A|/2). Since L occurs at least twenty times and H=5, that contribution is at least fifteen. Equality forces |A|=2, one A–A edge, and equality in every charging estimate. The two A vertices have no other outsider edges. Equality on B would give exactly |B| edges within B. If B were nonempty, that finite graph would contain a cycle. A planar diameter graph has odd cycles, and each odd diameter cycle meets every diameter edge. The A–A edge is disjoint from B, giving a contradiction. Therefore B is empty and |C|=5.

This step uses the established diameter-graph cycle property. Its transport to the final finite-set Lean assembly remains an explicit obligation.

## Separation of every old pair

The pinned graph checker enumerates 786 diameter diagrams. Sixty-two pass its separation hypotheses and all forty cover-six diagrams belong to that group. Root reran the checker and verified its complete classification of all 2,640 pairs in those forty diagrams.

A diameter pair has length D≥2(D−L). For a pair A,B with no common diameter mate, choose AV=BW=D. The absence of a common mate makes the crossed pairs short and the four points distinct. Ptolemy yields
\[
|AB|D\ge D^2-L^2.
\]
The induced diameter matching gives D²≤2L², hence D≤2L. Thus
\[
|AB|\ge\tfrac32(D-L)>\tfrac2{\sqrt3}(D-L).
\]

For a pair sharing a diameter mate V, the graph hypothesis excluding two leaf neighbors supplies an additional diameter AW=D. Triangle and four-cycle exclusion give VW,BW≤L. The normalized three-diameter lemma yields
\[
3|AB|^2>4(D-L)^2.
\]
Every old pair therefore exceeds the same strict threshold.

## The unique missing length

For a common-mate outsider u with old contacts A,C and mate V, the contact chord is at most L. Put the two circle centers on the perpendicular bisector of AC. Their inner and outer heights h,k satisfy
\[
h>0,\qquad k>h,\qquad 3L^2\le4h^2,\qquad
k^2-h^2=D^2-L^2.
\]
The positive-side conclusion follows from uV≤L and h≥sqrt(3)L/2. The center-gap lemma gives
\[
3(k-h)^2<4(D-L)^2.
\]
Consequently uV is smaller than every old pair length.

The application uses the previously established ordinary premise that the twelve old sites have at least eight distinct distances. Since the whole board has nine, the old set has exactly eight and each of the five common-mate displacements is the same missing global minimum t. This also proves that every old edge excludes rank one.

For fixed D,L,t, the identities k−h=t and (k−h)(k+h)=D²−L² determine h and k. The inner circle equation then determines the contact chord. All five common contact chords have one shared old length.

## Distinct common-mate centers

The triangle inequality gives D−L≤t, and the center-gap estimate gives 3t²<4(D−L)². Define
\[
K=D^2+t^2-L^2
 =2D(D-L)+\bigl(t^2-(D-L)^2\bigr).
\]
Thus K>0 and
\[
K^2\ge4D^2(D-L)^2>3D^2t^2.
\]

Translate a proposed common center to the origin. Let w be one of its diameter mates and let u,v be two outsiders at distance t from the center. Both outsiders are within L of w. Their squared-distance inequalities imply
\[
w\cdot(u+v)\ge K.
\]
If |u−v|≥t, the two radius identities give |u+v|²≤3t². Cauchy–Schwarz would then give
\[
K^2\le\bigl(w\cdot(u+v)\bigr)^2
\le D^2|u+v|^2\le3D^2t^2,
\]
a contradiction. Hence |u−v|<t, which violates the global minimum for two distinct sites.

MinimumNeighborUniqueness.lean records the projection threshold, the Cartesian short-chord theorem, and the arbitrary-plane uniqueness consequence. Its three declarations have complete source proofs and await native compilation. An exact integer regression checks 14,834 radius triples, 16,105 ordered cap-point pairs, and 1,428 distinct ordered pairs, with zero violations.

## Grouped finite supports

When exactly five old domains admit L, H≥5 forces the equality case. Removing global rank one is therefore valid. Each common contact chord belongs to a unique common-mate group because the diameter graph has no four-cycle. Every physical assignment supplies a common rank supported by five distinct groups.

A candidate rank supported by fewer than five groups is impossible. If it has exactly five supporting groups and one group offers a unique chord, that chord must carry the candidate rank. Taking the union of the allowed domains over all remaining candidate ranks preserves every physical assignment. With more than five supporting groups, the current rule keeps all domains.

Root re-executed the pinned implementation checker. It preserved all 10,864 exact grouped witnesses and all 10,864 relaxed witnesses, rejected all ten missing-support cases, preserved all thirty inactive diagrams, and rejected the recorded nine-color H=5 host. This replay uses the checked implementation itself. The mathematical preservation argument above supplies the separate soundness review.

The supplementary native workflow ae501db41a2418feec398f1b3af0d2c577bae92f checks eight modules and twenty-six declarations, including the new uniqueness, cap, trapezoid, and finite-support sources. Its actual kernel results remain pending.
