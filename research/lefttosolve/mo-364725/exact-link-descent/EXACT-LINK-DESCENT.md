# Exact link descent for physical boundary pairs and triples

Generation 12, owner mo364725-resume-20261206t0705z. Predecessor 75ca552d8e7c1ebbe711aed4007d91b1b90ae0cd.
This is a mathematical sufficient condition and an algebraic Lean candidate, not the registered root.

## Why change direction

The verified sharp rank-twelve witness at 84333f09e8ed2edbd323e69c974ea834efdc4138 (strict run 47540822662) already disproves arbitrary-restriction primitive-implies-unit. Its primitive kernel contains no nonzero ternary vector. Preserve that witness; the rank-twelve profile filters do not establish the original. The exact rank-fifteen result at 0744ecae5b854363f8b45174c57aadcacc31abf2 and special grade/roof rank-sixteen results at 8c4613758169299773c8d467134efbb1446bcadc and 804ecfa93d5ad625b83a589999bf5a7de533caa3 are the induction input here. The initial marked full-row-rank theorem at eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e passed strict run 47538492985. Neither result removes the outstanding root hypotheses.

## Exactness descent criterion

Take physical successive signed simplex-boundary restrictions A,D with im D=ker A integrally. Project A to an independent list of physical lower rows, preserving its kernel. Choose one such row r. Let H be the middle labels containing r and G the other middle labels. Divide the higher labels into inactive P (their D_H column is zero) and active Q. Let D0 be D restricted to G,P and L=D_H restricted to H,Q.

Then
  im D0 = ker A_G
if and only if every integral cycle y in ker L can be lifted to a full D-relation (z,y) for some integer inactive coefficient vector z.

Indeed extend a residual relation on G by zero on H, then lift by the full exactness hypothesis. Its active part y is a cycle. If it admits such a relation, subtract that lift to obtain a preimage supported only on P. Conversely, a cycle y has full boundary supported on G and in ker A_G; residual exactness expresses that boundary using P. Subtracting the inactive expression yields the required lift. This uses integral equalities, not rational rank or ambient saturation. If L is injective, the condition is automatic.

More precisely the map from ker L to ker A_G / im D0 given by y ↦ [D(0,y)_G] is onto, and its kernel is the projection of ker D onto Q. Thus the residual homology is exactly ker L / proj_Q(ker D). If a physical third boundary E is present and im E=ker D integrally, exactness of the residual is equivalent to
  im E_Q = ker L.
The Lean file proves the exactness equivalences and the injective case over arbitrary additive commutative groups, with no physical rank assumption. It does not formalize the quotient isomorphism, graph geometry or rank-fifteen theorem.

## Physical interpretation and lift

Every active higher simplex contains r and exactly two H-coordinates, because its incidence with r in AD is zero and there are exactly two possible middle faces containing r. Gauge each H row by the sign of its A entry at r; active columns become directed graph edges. Distinct H vertices have at most one joining upper simplex, so this is a simple graph. Thus L is its incidence matrix. Its forest minor is a unit minor of full rank; adjoining the complementary actual H columns lifts any actual integral basis of A_G, by the previously established exceptional-chambers argument. Removing r from A_G deletes only a zero row, so D0 and the reduced A_G remain literal physical restrictions. Since r was an independent row of A, the residual rank is at most rank A-1.

In particular:
* In an exact physical pair, if the active link graph at one chosen independent lower row is a forest, the residual pair is exact. Rank at most 16 therefore suffices at that row, by the exact rank-fifteen theorem. More generally such exactness-preserving row deletions may be repeated in successively projected charts until rank at most fifteen.
* With a third exact physical boundary E, the residual is exact precisely when the active link graph has zero integral first homology after attaching the triangles supplied by E. To verify this geometric description: a next upper simplex containing r is r plus three vertices. Its projected E_Q column has support among the three possible graph edges on the corresponding three H vertices. Since LE_Q=0, a nonzero column must be the entire oriented triangle (unit coefficients); if the next simplex does not contain r, its projection is zero. Conversely these nonzero columns are exactly the triangle boundaries of the indicated actual caps. In particular a chordal link graph in which every graph triangle has an actual cap meets the condition: split each simple cycle at a chord, and decompose arbitrary integral graph circulations into signed simple cycles. A forest needs no caps.
* Without a third exact physical boundary, it is still sufficient that each fundamental graph cycle has a full D-relation lift. For a triangle on vertices r+a,r+b,r+c, this is furnished by the full boundary-square identity of r+a+b+c when every other codimension-one upper face of that simplex is either retained in P or has zero restricted boundary. Chordal links with such fills also work.

This is not a claim that every exact physical chart has such a lower row or that the registered marked chart automatically has the required third exactness. That is the next geometric issue. It is an exactness-aware route beyond the disproved arbitrary-restriction conjecture.

## Five-vertex replay

Use all edges and triangles on five vertices, with r={0,1} (bitmask 3). All tetrahedra retained: A has rank six, D rank four with a unit rank-four minor. The active link is a triangle; E is the single 4-simplex, whose projected boundary caps the triangle. The residual A_G has rank five, seven columns, D0 rank two with a unit rank-two minor, hence exact.

Now omit tetrahedron 30 (vertices 1,2,3,4), an inactive one. The full pair is still integrally exact: AD=0, ranks add to ten, and D has a unit maximal minor, so its image is saturated and equal to the kernel. The active graph is unchanged, but D0 has rank one, leaving residual homology of free rank one. This exhibits why full pair exactness alone does not force exactness after arbitrary deletion of a lower star. The replay computes every indicated rank by integer elimination and produces explicit unit minors via Bareiss determinant computation; it also checks AD=0, A_G D0=0 and DE=0 in the capped case.

The standalone checker source and exact V8 output are in check.js and CHECK.json. The strict workflow repeats the checker under Node and separately checks the four Lean declarations, using the pinned Lean/Mathlib environment. Local Lean is unavailable; no kernel verdict is asserted for these declarations before native CI.
