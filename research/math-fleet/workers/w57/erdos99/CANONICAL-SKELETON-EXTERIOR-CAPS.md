# Exterior mobile capacity from the canonical diameter spectrum

2026-12-14 UTC. w57 generation 5 supporting research; no new kernel acceptance. Inputs: CANONICAL-NEUTRAL-FREE-STRONG-BLOCKS.md and CANONICAL-STRONG-BLOCK-CONNECTIVITY.md. All geometry below is written mathematics. Let A be an original one-separated triangle-free global optimizer, D>1, and S the unique nonsingleton stable block of the canonical neutral-free refinement. It is unit-connected and carries k>=ceil(D) original diameter pairs. Write H=conv(S), and let g_1,...,g_k be the successive gaps of the retained diameter directions modulo pi, so sum g_i=pi. This note bounds original mobile labels strictly outside H, without moving them.

## 1. Every skeleton hull boundary site is an original exposed diameter terminal

For p on the boundary of H choose an outward supporting normal v. No unit arc can enter p in the neutral-free graph on S: unit arcs strictly descend projection and p maximizes projection. Strong connectivity forces an entering diameter arc, so p is a diameter endpoint. Every diameter endpoint p with opposite endpoint y is uniquely exposed even in A by the normal (p-y)/D: if another x had (x-p) dot (p-y)>=0 then |x-y|^2>=D^2+|x-p|^2>D^2. In particular H has no collinear extra boundary labels. H is two-dimensional because otherwise projection perpendicular to its affine span would delete every arc, contradicting stability. Thus H is exactly the convex hull of the retained diameter terminals.

## 2. Exact paired cap area and endpoint bounds

List the 2k oriented diameter normals counterclockwise, u_j, with their terminal p_j and opposite terminal y_j=p_j-D u_j. Distinct unordered diameter pairs give distinct normals modulo pi: identical oriented diameter vectors imply coincident endpoints by the parallelogram identity. The oriented list is antipodal; each g_i occurs twice. The support points are in cyclic hull order, with repetitions allowed. Every vertex of H occurs on this list, and every direction on the list has the same support value for A and S.

Take successive normals u,v at gap g in (0,pi), with supporting terminals p,p', opposite terminals y,y'. Put a=p'-p, C=D(1-cos g), alpha=-a dot u, beta=a dot v. Supporting inequalities give alpha,beta>=0; for the opposite cap the corresponding numbers are C-alpha,C-beta, also nonnegative. The cross distances |p'-y| and |p-y'| are at most D, giving alpha,beta>=|a|^2/(2D). Hence |a|^2/D<=a dot(v-u)<=|a||v-u|, so |a|<=2D sin(g/2). The same bound applies to |y'-y|.

The two support lines meet at w. Their segments from p and p' to w have lengths beta/sin g and alpha/sin g, respectively (solve the two line equations in the oriented tangent coordinates). The cap triangle conv(p,p',w) has area alpha beta/(2 sin g). The opposite cap has area (C-alpha)(C-beta)/(2 sin g). Their SUM is at most C^2/(2 sin g)=D^2 sin^3(g/2)/cos(g/2), since alpha(C-beta)+beta(C-alpha)>=0. Their summed perimeters are at most 4D sin(g/2)+2D tan(g/2). A repeated support point gives a zero cap; the degenerate case can be omitted without increasing the bounds.

Every original site outside H lies in one of the nondegenerate cap triangles. Indeed a ray from an interior point of H to that site leaves H across an edge (or at a vertex, in which case at least one incident edge's supporting inequality is violated). Every hull edge connects successive distinct terminal vertices and occurs at a change of support point in the cyclic normal list. Beyond that chord and inside its two original supporting halfplanes the site belongs to the corresponding cap triangle. The same follows by taking any violated hull-edge inequality; its two support lines and chord line bound precisely that triangle. All original sites satisfy both terminal support inequalities.

## 3. Small gaps have zero exterior capacity; quantitative bound

The two slant sides of either cap have lengths <= C/sin g = D tan(g/2). Its base length is <=2D sin(g/2). Split the triangle from the apex to the base midpoint. By convexity of distance, every point in the first half is within D tan(g/2) of the first terminal (check the three vertices), and similarly for the second terminal. Consequently a cap containing an original label outside H must have g>=2 arctan(1/D). This statement is exact, including the possibility of equality.

Assume gmax=max g_i<=pi/2. Let N_out count original labels outside H. Assign each to one cap containing it. For any nondegenerate convex cap triangle T, the radius-1/2 disks centered at assigned labels have disjoint interiors and lie in T+(1/2)B. Steiner's formula therefore gives m_T <= 4 area(T)/pi + 2 perimeter(T)/pi + 1. Sum only over occupied caps; the total area and perimeter may be bounded by the paired sums in section 2. The number of occupied caps is at most 2pi/(2 arctan(1/D))<=2pi D (arctan x>=x/2 for 0<=x<=1, by its derivative). For g<=pi/2, sin(g/2)<=g/2, cos(g/2)>=1/2, tan(g/2)<=g, so pair area <=D^2 g^3/4 and pair perimeter <=4Dg. Hence

    N_out <= (D^2/pi) sum_i g_i^3 + (8+2pi)D
          <= (D^2/pi) sum_i g_i^3 + 15D
          <= D^2 gmax^2 + 15D.

This includes exterior sites not on the original boundary, and is stronger than a boundary vertex count. No claim that gmax=o(1) follows solely from k>=D. If such angular mesh control can be proved, the exterior mobile count is o(D^2); gmax=O(D^(-1/2)) would make it O(D). The independent face-capacity note handles sites inside H. The original near-unit matching may still be entirely internal to S. No new exact triangle or diameter decrease follows from this estimate alone.
