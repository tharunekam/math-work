# Every three-dimensional original on nine vertices extends

Let X be an integral-acyclic three-dimensional simplicial complex on nine vertices. There is an integral-acyclic extension Y of dimension three on the same vertices containing the complete two-skeleton. No condition on the old number of tetrahedra, shape of the lower faces, symmetry, or peelability is imposed. W01 previously resolved several nine-vertex overlap classes and every original through eight vertices. The argument below completes the entire parameter (9,3).

## A dense criterion in every dimension

Let a finite integral-acyclic X have dimension n≥2 on m vertices. Let f count its top faces, let K be the simplicial closure of just those top faces, and let T count the occupied ridges of K (faces with n vertices). Every (n−1)-cycle of K has an integral filling in X, and that filling uses only top faces of K. The top boundary is injective. Thus rank ∂_(n−1)(K)=T−f. Inside the complete simplex the rank of ∂_(n−1) is binom(m−1,n−1), for example by coning to one vertex. In particular T≤f+binom(m−1,n−1).

Fix an apex a, let d_a count the old top faces containing it, and let t_a count its incident occupied ridges. In the exact relative chains of deletion modulo link, write Q for the top boundary and E for the next boundary. Q is injective, with h=f−d_a columns and image ker E. Its nonzero rows are exactly the T−t_a occupied ridges avoiding a, less the d_a distinct opposite ridges of the cap faces through a. Indeed an occupied ridge avoiding a that is not opposite an old cap must lie in an off-apex old top face. Lower faces outside K supply only zero rows of Q. It follows that, on the active row coordinates of Q, the E-column rank equals

`(T−t_a−d_a)−(f−d_a)=T−f−t_a.`

All other E-columns are coloops because every relation vanishes outside the active coordinates. The active rank therefore bounds the rank of all relevant matroid components. By double-counting apex-ridge incidences some a has t_a≥ceil(nT/m). At that apex the active rank is at most

`floor((m−n)T/m)−f ≤ floor(n·(binom(m−1,n)−f)/m).`

This uses (m−n)binom(m−1,n−1)=n binom(m−1,n). W01's relative rank-or-corank-nine theorem therefore supplies a prescribed-apex completion whenever n·(binom(m−1,n)−f)<10m. The sparse criterion from the complementary top count is (m−n−1)f<10m. The rank-or-corank input is W01's NINE-ELEMENT-UNIT-BASES.md, archived at cd97f75976c0a8368f0ecf97e35b75cd25c3a37f in the resume-2316/signed-basis/n4-interface directory.

## The nine-vertex cases meet

For m=9 and n=3, the dense rank bound is floor((56−f)/3). It is at most nine for every f≥27. For f≤25, some apex is avoided by at most floor(5f/9)≤13 original tetrahedra. After removing all globally free off-apex top pairs, the resulting chart has at most thirteen off-apex tetrahedra and extends by the certified physical theorem in TWENTY-FIVE.md. Lifting the singleton pivots preserves all prescribed old top faces.

It remains to consider f=26. If T≤53, choose a vertex in at least ceil(T/3) occupied triangles. The active rank at this vertex is at most floor(2T/3)−26≤9. We may therefore take T=54, the maximum allowed by T≤26+28. Some occupied triangle belongs to a unique tetrahedron σ: if every triangle had at least two cofaces there would be at least 108 tetrahedron-triangle incidences but 26 tetrahedra give only 104. If some vertex lies in at least 13 top tetrahedra, it already has at most 13 off-apex tetrahedra. Otherwise all nine degrees are at most 12, with sum 104. At least five vertices have degree 12, since the total shortfall from 9·12 is four. One of them lies outside the four vertices of σ. At that apex there are 14 old off-apex tetrahedra, and removing σ with its free triangle reduces this to 13. The same residual theorem and physical lifting finish the last case.

The signed census needed at residual thirteen is pinned at 3224ca95c7b142ef54d2aa37126ef77c31c1dfc9; the all-ground-set residual-eleven rank argument is cc158012612bbaf234d2c06d5fa69dec8499b21d. The finite root statement here is an ordinary proof with reproducible exact integer checks. Its unrestricted counterpart remains open.
