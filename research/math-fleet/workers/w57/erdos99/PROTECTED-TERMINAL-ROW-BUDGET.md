# Protected terminal budget from the verified row inequality

w57 generation 3, 2026-12-10 UTC. Written mathematical consequence, not a new Lean-checked theorem. Inputs: DIAMETER-COUNT.md (native row/chord chain and dominated selection), PINNED-PRUNING-AND-ANCHOR-INJECTION.md, STRADDLED-TERMINAL-PEELING.md. No assumption of global lattice alignment.

**Theorem.** Let A be any original n-point planar one-separated triangle-free global diameter optimizer with diameter D>2. At least ceil(D)-2 distinct ORIGINAL diameter endpoints have at least two ORIGINAL exact unit neighbors. More precisely there is a same-cardinality triangle-free optimizer B with unit and diameter edges subsets of A on the same labels, whose positive-unit-degree graph S is connected, contains every diameter edge, and has the following budget. Let t be its number of diameter edges, T its diameter endpoint set, L its number of degree-one unit-contact terminals, and K the connected unit graph obtained from S by deleting those L terminal leaves. If b_K is its outer boundary walk length (counting both traversals of every exterior bridge), then

    t >= L + b_K/2 >= L + diam(K) >= L + D - 2,
    |T|-L >= b_K/2.

In particular, even if many leaf terminals are straddled, the surviving diameter skeleton cannot consist only of leaf terminals. The result strengthens the previous bound on the surviving chord count by charging one entire diameter edge credit per leaf terminal. The protected endpoints and their two contacts transfer to the original A by inclusion of labels; no assertion that positions of B equal those of A is required.

## Proof

Use precisely the dominated optimizer selection of DIAMETER-COUNT.md: first remove cross-component diameter edges by the vector-preserving component translation, then minimize the sum of the numbers of unit and diameter edges over all feasible same-cardinality labeled realizations whose active edge sets are subsets of that input's. Global optimality and separation are preserved, so B is a genuine optimizer at the original n. The native chord-count proof gives connectedness of S, the inclusion of every diameter in S, and the row inequality

    2s <= m+t+2,

where s=|S| and m is the number of unit edges of S. This use of the row inequality requires the dominated contact-minimal selection; it is not asserted for an arbitrary outcome of the earlier pinned pruning process. All diameter endpoints have a positive unit degree. In particular S is connected and has diameter D. Triangle-freeness is inherited from A.

For any diameter terminal x with one unit neighbor, that neighbor cannot itself be a degree-one unit vertex: otherwise those two vertices form an isolated component of S, whereas a connected S of diameter D>2 has more than two vertices. Thus none of the L leaf deletion edges coincide and each removed vertex has its unique neighbor in K. Removing these leaves does not disconnect the remaining vertices (a simple path between remaining vertices cannot visit a leaf internally). K is nonempty, with s'=s-L vertices and m'=m-L unit edges. It is one-separated, planar and triangle-free.

Choose a diameter pair p,q of B. Each endpoint lies in S; replace a deleted endpoint by its unique unit neighbor, and keep an undeleted endpoint fixed. The two replacements p',q' lie in K and satisfy |p'-q'| >= D-2 by the triangle inequality. Since D>2, K has at least two vertices. More generally its diameter is at least D-2. Apply the outer-face edge bound from DIAMETER-COUNT.md to K:

    m' <= 2s'-2-b_K/2.

Indeed every bounded face has boundary length at least four, and Euler's formula and double counting give the inequality. An extreme pair realizing diam(K) is exposed and lies on the outer walk. Its two complementary walks each have total unit-edge length at least diam(K), so b_K >= 2 diam(K); this also covers a two-vertex graph and bridges. Substituting s=s'+L and m=m'+L into the row inequality gives

    2s'+L <= m'+t+2 <= 2s'+t-b_K/2.

Therefore t >= L+b_K/2. The standard planar diameter graph edge bound t<=|T| (already used in PINNED-PRUNING-AND-ANCHOR-INJECTION.md) gives the second displayed inequality. Since |T|-L is integral, it is at least ceil(D)-2. Each of these protected terminal labels has a diameter edge and two distinct unit edges in B, hence the same edge labels in A. This proves the theorem for the original A.

## Stronger graph-distance form and independent consequence

The published Eppstein triangle-free penny graph bound (Theorem 2, JGAA 22 (2018), cited in DIAMETER-COUNT.md) gives m' <= 2s'-2-d_K for graph diameter d_K. The same substitution gives |T|-L >= t-L >= d_K. This can improve the Euclidean D-2 budget for a long winding contact skeleton. It requires the connected triangle-free unit graph K, not an assertion that K is a global optimizer of smaller cardinality.

In fact for ANY distinct x,y in K, both complementary outer walks between exposed x,y have length at least |x-y|; the row budget therefore controls perimeter as well: perimeter(conv K) <= b_K <= 2(|T|-L). The first inequality follows because projection variation of a closed polygonal walk containing the convex hull vertices is at least twice the width in each direction; integrate over half a circle, or shortcut to the convex hull order. Every original terminal of B lies within distance one of K, so conv(T) is contained in conv(K)+ closed unit disk. By monotonicity of convex perimeter and the parallel-body perimeter formula, perimeter(conv T) <= 2(|T|-L)+2pi. These are perimeter estimates on B only, not on the original coordinates.

Combining the main theorem with the existing TWO-CONTACT-PHASE-EXTENSION.md and tangent-case refinement in STRADDLED-TERMINAL-PEELING.md: for any single approximate triangular lattice phase in the ORIGINAL configuration, at error <=C/D, all but O(D^(2/3)) of at least ceil(D)-2 protected original terminals must have at least one ORIGINAL unit neighbor outside that phase's aligned sites. Otherwise two aligned neighbors would place that terminal among the exceptional boundary count of the prior theorem. Since every site of a triangle-free configuration has unit degree at most five, choosing one such neighbor per protected terminal yields at least (ceil(D)-2-O(D^(2/3)))/5 distinct off-phase sites with exact original unit contact to protected terminals. This locates a linear boundary-contact defect population, rather than only counting arbitrary off-phase sites. This conditional consequence assumes the prior quantitative phase-contact result; no phase alignment is inferred.

## Scope

The principal protected-terminal count uses already checked row/chord ingredients and an elementary written graph deletion argument. It has not been independently reviewed or compiled in Lean as a new statement. The native row count on selected B must not be applied to arbitrary A directly. The graph-distance and perimeter estimates apply to B; the count of distinct protected terminals and their two unit edge labels holds in A. No contradiction with the original positive-density nonunit matching, or proof of the unrestricted exact triangle statement, is claimed. Next: exploit these unavoidable two-contact boundary vertices and their off-phase unit neighbors, instead of trying to eliminate every singly anchored terminal.
