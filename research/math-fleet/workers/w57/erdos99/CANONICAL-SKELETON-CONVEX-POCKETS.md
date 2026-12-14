# Canonical skeleton: convex hull pockets and simultaneous refill obstruction

2026-12-14 UTC; w57 generation 5 supporting work. Written mathematics only, not kernel-checked. Inputs: CANONICAL-SKELETON-EXTERIOR-CAPS.md and CANONICAL-SKELETON-FACE-BUDGET.md at 05e0b6bc95b606cf6ec748fc8e4b046d6cf257c4. A is an original one-separated triangle-free global diameter optimizer of diameter D>1. S is its canonical stable skeleton, U its connected original unit graph, H=conv(S). Every hull vertex is an exposed diameter terminal and every nonterminal lies strictly inside the convex hull of its U-neighbors, by the preceding notes. All claims below are conditional on these established skeleton properties; no new proof of the unrestricted root is asserted.

## 1. Convex pocket decomposition

Add every missing edge of the polygon H to the straight-line plane graph U, obtaining W. This is planar since all old edges lie in H and every S-site on its boundary is a strict hull vertex. W is 2-vertex-connected: for any x in S, every component of U-x contains a terminal, by the terminal-free separator theorem; the hull cycle minus x joins all those terminals, so W-x is connected. (There are at least three hull vertices.) Thus every face of W has a simple polygon boundary.

Each added hull edge is incident to the unbounded face of W and exactly one bounded face. The old bounded faces persist. Euler's formula shows that adding j edges creates j new bounded faces. Each new bounded face contains at least one added edge (otherwise its simple boundary was already a cycle in U with a bounded interior). Consequently each contains exactly one, called its base, and all its remaining edges form a simple unit path in U, called its chain. The new faces are precisely the pockets of the original unbounded U-face within H, together with the relative interiors of their bases for purposes of assigning original sites. An original label outside S cannot lie on a U-edge; an original label on H's boundary outside S must be in the relative interior of an added base.

Each pocket is strictly convex. At any nonterminal vertex, the U-neighbors have directions not contained in a closed semicircle, hence every angular gap between consecutive incident U-edges is strictly less than pi. The same is true for its W-face angle. At a terminal the pocket angle is at most the strict convex hull angle, less than pi. Thus every polygon interior angle is less than pi. This argument also applies to the old bounded faces of W, since every face vertex is either a terminal or a nonterminal. In fact U's old bounded faces were unchanged and simple, so they too are convex.

For a pocket i let c_i be its base length (>1), L_i its integer chain length, and a_i its area. If b denotes the outer face walk length of U and P the perimeter of H, then
    sum_i (L_i-c_i) = b-P.
Indeed the old outer edge occurrences are exactly the chain edges of pockets, plus hull edges already present in U. A bridge on the old outer walk is counted twice and is incident to two different pockets in W, so multiplicities agree.

## 2. Explicit capacity and length-excess charge

Let m_i count original mobile labels in the pocket interior or relative interior of its base. Every such label q has distance at least sqrt(3)/2 from the entire unit chain, by the earlier segment clearance lemma.

The pocket lies in the closed ellipse with foci the base endpoints and major axis length L_i: every chain vertex has sum of distances to the endpoints at most L_i by following the two pieces of the chain, and that sublevel set is convex. The pocket is in one half of the ellipse cut by the base line. Hence
    a_i <= (pi/8) L_i sqrt(L_i^2-c_i^2).
The radius-1/2 closed half-disk at q on the inward side of the line through q parallel to the base lies in the closed pocket: it stays in the base halfplane and cannot cross a chain segment by clearance. These half-disks have disjoint interiors for distinct original sites. Therefore
    m_i <= 8 a_i/pi <= L_i sqrt(L_i^2-c_i^2).
If m_i>0, the ray from q in the inward normal direction to the base meets the chain at a point at distance at least sqrt(3)/2. That point has height at least sqrt(3)/2 above the base, whereas the ellipse's maximal height is sqrt(L_i^2-c_i^2)/2. Thus L_i^2-c_i^2>=3.

Moreover L_i>=4 if m_i>0. From q each chain unit segment has subtended angle strictly less than pi/3 in absolute value (equality would make an exact original unit triangle). If q is interior, the chain's total signed angle is 2pi minus the base's angle, hence >pi. If q is on the base, the chain sweeps pi by taking the limit from interior points; all chain endpoints stay a positive distance from q. In either case fewer than four chain segments cannot supply the angle.

Writing J for the occupied pockets and M=max_{i in J} L_i (zero if empty), Cauchy-Schwarz and L_i+c_i<=2L_i give
    sum_i m_i <= sqrt(2 (sum_{i in J} L_i^3)(b-P))
              <= M sqrt(2 b (b-P)).
Also |J| <= (2M/3)(b-P), since L_i-c_i>=3/(2L_i)>=3/(2M) on J. This supplies an explicit original-coordinate capacity for the previously untreated region. No bound on M or b-P of the necessary asymptotic strength has yet been proved.

## 3. Independent simultaneous refill inequality from true optimality

For any collection of pockets and/or old bounded faces, let R_i be their open interiors, m_i the number of original non-skeleton sites assigned to them (including relative interior of an added base if selected), and
    E_i = {x in R_i: dist(x, boundary R_i)>1}.
Let tau be the minimum vertex-cover cardinality of the FULL original diameter graph of A. Then
    sum_i max(0, ceil((2/sqrt(3))*area(E_i))-m_i) <= tau-1.

Proof: in each selected cell an independently translated unit triangular lattice has expected count (2/sqrt(3))*area(E_i) in E_i, by integrating its translation over a fundamental parallelogram. Counts are bounded integers, so some translation attains at least the ceiling. Refill only cells with positive gain: delete their assigned original mobile sites and insert those lattice sites. Each inserted site has distance >1 from every point outside its cell, including all retained original labels and other inserted sites in different cells. Within a cell the new lattice is one-separated. All new sites are in the interior of H; they have distance strictly less than D from every point of conv(A), by strict convexity of squared norm and expressing an interior point of H as a convex combination of at least two distinct skeleton points. Therefore the only possible diameter-D pairs in the enlarged configuration are surviving original pairs. Delete an original vertex cover of the original diameter graph (only vertices still present need be removed). If total gain were >=tau, the resulting packing would have at least n sites and all pairwise distances <D. Any n-site subset would contradict global minimality. This proof permits exact triangles in the competitor; it does not infer their presence in the original A.

The capacity upper bounds and this necessary simultaneous lower-density inequality constrain the same convex pocket decomposition. Large pockets can still have nearly optimal mobile density; the inequality by itself is not a contradiction. No exact unit triangle, no unconditional shortage of pockets, and no root theorem is claimed.
