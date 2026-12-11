# Original near-grid mosaics cannot carry the original diameter graph at sub-square-root complexity

2026-12-11 UTC; w57 generation 3. Conditional written consequence of SIMULTANEOUS-FLAT-STRIP-BUDGET.md (b7c5c19766cf9beceebbd37f451727b8c68e4463) and the original diameter-count theorem. Not a new Lean acceptance, not a general patch extraction theorem.

Consider an ORIGINAL one-separated optimizer A with diameter D>=1600. A near-grid patch means a collection of original sites
    p_ij = p_00 + sum_{a=1}^i u_a + sum_{b=1}^j v_b,
       0<=i<=m, 0<=j<=k,
with m,k>=1, all u_a,v_b unit vectors, and directions of each family within epsilon=10/D of a fixed direction u_0 or v_0. Require that the angle between the chosen oriented representatives u_0 and v_0 lies in [pi/4,3pi/4] (after swapping family order and reversing one family as needed). This holds for near-unit rhombi with uniformly narrow directions at sufficiently large D, but is an explicit hypothesis; no assertion that every extracted patch has it for every intermediate track.

## 1. Original diameter terminals cannot be interior grid vertices

If 0<i<m and 0<j<k, the four displacements to the original neighboring grid sites are -u_i, u_(i+1), -v_j, v_(j+1). Their cyclic angular gaps are at most 3pi/4+2 epsilon<pi, and their order follows from the minimum reference angle pi/4>2 epsilon. Thus these four vectors positively span R^2 (they cannot lie in any closed halfplane through the origin). The origin lies strictly inside their convex hull, by elementary separating-hyperplane geometry. Therefore p_ij lies strictly inside the convex hull of its four original neighbors, hence in int(conv(A)). It cannot be an endpoint of an original diameter edge. This does not require p_ij to be in a selected minimal core and does not require its neighboring faces to be empty.

Consequently only i=0,m or j=0,k vertices of such a patch can be original terminals. In the cases m=1 or k=1 all vertices are boundary vertices, consistent with the statement.

## 2. Each of the four boundary chains lies in a fixed-width strip

Project a full u chain onto u_0. Each step has projection >=cos(epsilon)>0. Its endpoint difference is a difference of original sites and has norm <=D, so m cos(epsilon)<=D. Each step's absolute transverse projection is <=sin(epsilon). The total transverse range of the chain is bounded by m sin(epsilon)<=D tan(epsilon). For D>=1600, epsilon<=1/160, and elementary sin(epsilon)<=epsilon, cos(epsilon)>=1-epsilon^2/2>=1/2 give D tan(epsilon)<=20. The same holds for k and the v chains. Thus the four boundary chains belong to four strips of width <=20.

## 3. Joint original diameter-edge obstruction

For J such patches (no requirement that they be disjoint, that they have the same directions, or that they have comparable cardinalities), all original diameter terminals belonging to their union are in the union of at most 4J strips of width 20. The simultaneous flat-strip theorem therefore bounds the number of original diameter edges having an endpoint in the union of patches by
    O(D^(2/3) J^(2/3)+J).
If there are additionally c exceptional original terminal sites, the total number of edges incident to patches or exceptional sites is bounded by the preceding term plus
    c+(36 pi^3)^(1/3) D^(2/3) c^(2/3),
using the original degree cube budget.

For a sequence of triangle-free original optimizers, the verified original chord count is >=D. If every original diameter edge has at least one endpoint in one of the J near-grid patches or among the c exceptional sites, then
    D <= C [D^(2/3)(J^(2/3)+c^(2/3))+J+c]
with a uniform absolute constant C for all sufficiently large D. Hence J+c=Omega(sqrt(D)). In particular J=o(sqrt(D)) and c=o(sqrt(D)) are impossible simultaneously. The same conclusion holds if only all but o(D) original diameter edges are covered. This is about original diameter constraints, not the distinct positive-density matching of almost-unit NONunit edges.

This converts the near-grid mechanism into a complexity obstruction: a mosaic of a bounded (or sub-square-root) number of near-direction original grid pieces cannot by itself contain a positive proportion of the original diameter constraints, even if it occupies a substantial fraction of the bulk. It leaves open a diffuse boundary of exceptional sites, multiple defect cages, and arbitrary off-core sites. It does not establish patch covering at the relevant scale and therefore does not settle the unrestricted exact unit-triangle theorem.
