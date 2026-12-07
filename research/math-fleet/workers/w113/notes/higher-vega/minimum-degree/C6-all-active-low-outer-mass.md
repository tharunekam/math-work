# All active six-landmark obstructions in the low outer-mass range admit a sparse half

Use the nine physical classes of C6-boundary-half.md. Suppose exactly one outer diagonal, A0–B0, has edges. Its side mass is T=t0. Set J=t1+t2, k=|t1−t2|, s=T+J and D=1/3−2T. If s≤1/4 there is a physical fractional half of unordered cost at most 1/50. In the residual range T≤1/6, J+6k²≤7/75 and X1–X2 nonempty, the explicit certificate proves the sharper 7/360. Its largest actual polarized coefficient is 22361/1152000.

The earlier independent-set/fill arguments handle T>1/6 and an empty X1–X2. For T≤1/6, J+6k²≥7/75 the two selectors from the one-active source at 2e5f460ae4fc15168e7a4413440e5929f96174da give an upper bound of 1/36−J/12−k²/2. It remains to prove the stated residual bound. The result here also covers that range of T,J,k in any graph with the six-landmark constraints, whenever the same physical binding and both pairs are present; s≤1/4 is used in joining the previous cases.

## Two pairs each have a definite side at each central vertex

Let X=X0, of mass x0=1/3−J. Write P for the bipartite graph on A0,B0 and Q for that on X1,X2. A vertex is called isolated only relative to its designated pair. Their side masses are T,T and x1=T+D−t2, x2=T+D−t1.

On an actual P edge its endpoint degrees in P sum to at least x0, since their needed X-neighborhoods must be disjoint. Hence the mass each nonisolated vertex misses in its opposite P side is at most 2T−x0=J−D. The isolated mass a+b of the two P sides is also at most J−D, by applying the same bound on the sum of the two deficits. On an actual Q edge, let r and r' be the endpoints' missed masses on the opposite Q side. Their X-neighborhoods must have masses at least T−t1+r and T−t2+r'. Disjointness gives r+r'≤D. Each nonisolated Q vertex therefore misses at most D, and the sum c+d of the two Q-isolated masses is at most D.

For any vertex in X, at least one of its two Q-neighbor masses is at most D. If it sees a nonisolated vertex on the opposite side, triangle-freeness gives this bound. Otherwise all its neighbors on that side are isolated, which gives the same bound. It consequently needs at least T+min(t1,t2)−D in P. If it had nonisolated P neighbors in both sides, each of its P-neighbor sets would have mass at most J−D. This is impossible when T+min(t1,t2)+D>2J. Its total P-neighbor mass is now at most T+a+b≤T+J−D. It needs at least T+2D−J in Q. If T>J this exceeds 2D, so it likewise cannot meet nonisolated vertices in both Q sides.

Both tests hold over the whole residual range. The bound J+6k²≤7/75 gives J<1/9, while D≤J implies T≥(1/3−J)/2>J. Further,
3J+k≤7/25+k−18k²≤7/25+1/72<1/3.
Since 2(T+D)≥1/3, this implies 2J<T+D+min(t1,t2). Every X vertex can therefore be assigned one P side and one Q side for its nonisolated neighbors.

## A perfect matching forces equality of both deficit budgets

Use sites 0,1 for the nonisolated P sides and 2,3 for the nonisolated Q sides. Put X into quadrants 4=(0,2), 5=(0,3), 6=(1,2), 7=(1,3). Sites 8,11 are the P-isolates on A0,B0, respectively; 9,10,12,13 are A1,A2,B1,B2; 14,15 are the Q-isolates on X1,X2. The first fourteen have the original edges of the two-scale template (58d29f1f83c98eac5dbff61697f7e0c7a614eca2). Both added sites may see all four X quadrants; also 14 sees 9,12 and 15 sees 10,13. These 44 edges form a triangle-free supergraph of all actual weighted incidences. In particular, an isolated pair endpoint may still have edges outside that pair.

The capacity constraint on each occupied quadrant is obtained by adding all of its possible neighbor masses:
- Row 0, column 2 requires b+d≥t2; row 0, column 3 requires b+c≥t1.
- Row 1, column 2 requires a+d≥t2; row 1, column 3 requires a+c≥t1.

All four nonisolated sides must have some neighbor in X. A P endpoint needs at least x0−T=T+D−J>0. A Q endpoint needs at least T−max(t1,t2)>0. Thus this two-by-two support has no empty row or column and contains a perfect matching. Relabel the P rows so that (0,2) and (1,3) are occupied. The two inequalities on those cells imply a+b+c+d≥J. The preceding upper bounds force
a+b=J−D, c+d=D, b=t2−d, a=t1−c.
The X row and column marginal lower bounds all become equalities. For example the upper row has mass T−a, and the first column has mass T−t1+d. Their difference is c−d.

## The complete normalized parameter domains

In this section only, multiply every physical mass by 6 and every unordered cost by 36. Write u=6t1, v=6t2, and reuse a,b,c,d,T for their scaled versions. Exchange the inactive indices so u≥v. A positive Q-isolate in the X2 side needs x0+2t2≥1/3, hence v≥u; when u>v this forces d=0. If u=v we may swap both pairs' labels to take c≥d without disturbing the designated matching. Put m equal to the mass of quadrant 6. Then
T=1−(c+d)/2, a=u−c, b=v−d, P=T−a, Q=T−b,
and the sixteen capacities in numerical order are
(P,Q,Q,P,T−u+d−m,c−d+m,m,Q−m,a,u,v,b,u,v,c,d).
In particular they are affine in the parameters. The residual implies u+v≤14/25. At a positive quadrant 6 one must have a≥b; at a positive quadrant 5 one needs b≥a. If m>0, both quadrants are positive because c≥d. Hence a=b and c−d=u−v.

The following four domains cover all admissible weight vectors. Some domains include additional nonnegative weight vectors, which the checker covers as well.

| Domain | Parameters |
|---|---|
| A1 | u=v=e≤7/25, 0≤d≤c≤e, m=0 |
| A2 | 0≤v≤u, u+v≤14/25, 0≤c≤u, d=m=0 |
| B1 | u=v=e≤7/25, c=d in [0,e], 0≤m≤1−e |
| B2 | 0≤v≤u, u+v≤14/25, c=u−v, d=0, 0≤m≤1−(3u−v)/2 |

A1 is a tetrahedron. The three other domains are prisms over triangles with affine nonnegative height. Use the ordinary staircase triangulation, discarding only tetrahedra with coincident corners. For a proof that these tetrahedra cover the prism, fix barycentric coordinates on the base triangle. In the tetrahedron with two copies of corner j, the achievable height interval runs between the cumulative contributions from top vertices after j and those including j. The intervals concatenate from 0 to the entire affine height. This gives nine nondegenerate initial tetrahedra. Every subsequent edge midpoint split covers its parent.

## The 149 physical interpolation certificates

Run `python verify_c6_active_simplices.py` next to `c6-active-simplex-policies.json`. The independent standard-library verifier reconstructs all nine parameter domains, each midpoint and its two children, each 16-coordinate capacity and every physical graph edge. On each final tetrahedron it checks four half vectors, with the correct mass and coordinate bounds. The unordered polarization is evaluated as one half of the sum of the two cross products on each actual host edge. All ten polarized coefficients are at most 7/10 in normalized coordinates. For any barycentric mixture of the corners, the same mixture of the four selectors has the required mass and fits the interpolated capacities. Bilinearity and the sum of squared/paired barycentric coefficients give the bound 7/360 in the original units.

The exact Fraction replay used 63 distinct capacity vectors, 140 midpoint splits, 149 leaves and 1,490 polarized controls. Its raw packet digest is 6d7bd1dc60448812475a09257674e61de9afb1b53002db2501dd8a9795cddb6a. The independently recomputed stream of rational controls hashes to 089c594396aed99fb29685c45f11506abfec436bddea80de8250aae0a39f8549.

The separate lower bound on aggregate active diagonal cover mass from the phase-order argument rules out two or three active diagonals when s≤1/4. Combined, these statements settle every case in that range having at least one active diagonal. The case with no active diagonal has its own ordered circular reduction.
