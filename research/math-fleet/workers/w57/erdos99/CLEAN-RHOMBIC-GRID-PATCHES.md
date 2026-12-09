# Clean rhombic grid patches and direction concentration

2026-12-08 UTC. w57, generation 2. Written mathematics only; no Lean replay or independent review. Inputs: RHOMBIC-AREA-EXCHANGE.md and TERMINAL-HARMONIC-CORE.md. Let A be an original triangle-free global optimizer, D>1 its diameter, H a minimum hereditary local contact core at the original coordinates, h=|H| and t the number of its diameter endpoints. Use the notation b,e,P_def from RHOMBIC-AREA-EXCHANGE.md. In particular P_def<=20t-30, t<=4D, and E=sum_F(theta_F-pi/3)<=C_* D over all bounded rhombic faces F. Here C_* is the absolute constant in that note, and theta_F is the acute angle. This note uses global optimality only through those established written lemmas and hereditary minimality.

## 1. All but O(D) core vertices are four-valent with only rhombic incident faces

Let B consist of vertices incident to the exterior or a nonrhombic bounded face. Counting occurrences in the corresponding face walks gives |B|<=P_def, including bridges and repeated vertices. Every terminal is exposed by a diameter partner and belongs to B. Every nonterminal has degree >=3 by the terminal-harmonic property. Every vertex has degree <=5: the smaller angle between any two unit neighbors is >pi/3 by triangle-freeness and separation, so six or more neighbors are impossible. Every vertex outside B has degree >=4, since each incident rhombic corner angle is strictly less than 2*pi/3, and three or fewer such angles cannot sum to 2*pi.

Euler gives sum_x(4-deg(x))=4+b+e>0. Thus the total number of degree-five vertices is at most the total positive contribution from degrees <=3, which is at most |B|+2t (all nonterminals have degree >=3 and all terminals degree >=1 by connectedness). Let Z be B together with all degree-five vertices. Then

    |Z| <= 2P_def+2t <=42t-60 <=168D.

Each vertex outside Z has exactly four incident unit edges, all four sectors between consecutive edges are bounded rhombic faces, and the cyclic order is well-defined. These are original sites, not sites of a replacement packing.

For every integer k>=1, the number of core vertices at contact-graph distance <=2k from Z is at most |Z|(4k+1)^2. Indeed graph distance bounds Euclidean distance, and the disjoint open disks of radius 1/2 centered at one-separated sites within Euclidean distance 2k of a fixed site lie in a disk of radius 2k+1/2. Comparing areas gives (4k+1)^2. This argument does not require a bound on graph-ball volume from abstract graph theory.

## 2. Exact embedded rectangular patches

Every vertex x at contact-graph distance >2k from Z is the corner of an embedded k by k rhombic grid, with (k+1)^2 distinct original sites

    p_ij = x + U_i + V_j, 0<=i,j<=k,
    U_i=sum_{a=1}^i u_a, V_j=sum_{b=1}^j v_b,

where each u_a and v_b has length one. Every grid cell is an actual distinct bounded rhombic face. No assertion that u_a or v_b is constant is needed.

Construction: choose two consecutive incident edges at x, directed along the bottom row and the left column in positive orientation. Continue the bottom row by taking the cyclically opposite edge to the incoming edge at each vertex. Choose the face on the positive side of each directed row edge. Consecutive such faces share the unique intervening edge: at the common vertex the incoming and outgoing row edges are opposite in the four-edge cyclic order, and the intervening sector on the chosen side is split by exactly one edge. Their opposite edges form the next row. At each common top vertex those two consecutive top edges are again opposite in the cyclic order, because the two faces below share the intervening edge and occupy consecutive sectors. Each remaining sector is also a rhombic face. Repeat for k rows, using the positive side throughout. At the left endpoint the next vertical edge is cyclically opposite the previous incoming vertical edge. All constructed vertices are at graph distance <=i+j<=2k, and hence outside Z. This induction constructs the indexed cells even before proving that their vertices do not repeat. The parallelogram identity ensures the horizontal vector of column a is independent of row and the vertical vector of row b independent of column, giving the displayed coordinates.

For every a,b, det(u_a,v_b)>0 since the cell is traversed counterclockwise, and the angle from u_a to v_b lies strictly between pi/3 and 2*pi/3 (both diagonals exceed one). Thus all det(u_a,v_b)>sqrt(3)/2. To prove injectivity, a difference of two indexed vertices is U+V with U a signed sum of a consecutive horizontal block, V a signed sum of a consecutive vertical block, with one common sign within each block. If both blocks are nonempty, det(U,V) is a signed sum of strictly positive cross determinants, hence nonzero, so U+V cannot vanish. If only U is nonempty, det(U,v_1) is nonzero; similarly for V. Therefore all vertices are distinct. Every indexed cell is an actual face by construction, and no two cells coincide since their four distinct vertex-index sets differ. The interiors of these faces are disjoint. This rules out a possible self-identification of the abstract developed grid without invoking a simply connected neighborhood.

## 3. Direction concentration in an almost-unit rhombic grid

Fix 0<delta<pi/6 and 0<eta<1. Call a cell bad if theta_F-pi/3>delta. If at most eta*k^2 cells of a grid are bad, then one of its two step families has at least (1-eta)k members in an arc of length 2delta on the oriented unit circle.

Choose a horizontal step u_a with at most eta*k bad cells in its column by averaging. Lift the angular coordinates alpha_i of the horizontal steps and beta_j of the vertical steps to real numbers satisfying

    pi/3 < beta_j-alpha_i < 2*pi/3    (all i,j).

Such lifts exist: set alpha_1=0, take beta_j in (pi/3,2*pi/3), and alpha_i in (beta_1-2*pi/3,beta_1-pi/3) contained in (-pi/3,pi/3). All differences then lie in (0,pi); the cross determinant and rhombus angle condition force the displayed inequalities.

Each good cell in column a has beta_j in one of the intervals [alpha_a+pi/3,alpha_a+pi/3+delta] and [alpha_a+2*pi/3-delta,alpha_a+2*pi/3]. If all good vertical steps lie in one interval, that family has >=(1-eta)k steps in an arc of length delta. Otherwise pick beta_low from the first interval and beta_high from the second. For every i the universal cross inequalities imply

    beta_high-2*pi/3 < alpha_i < beta_low-pi/3,

so all horizontal steps lie within delta of alpha_a. This proves the alternative, including varying step vectors and arbitrarily small positive angular excess. It also identifies a specific obstruction to a simultaneous near-parallel shear: if the vertical family occupies both extreme-angle classes, the entire horizontal family is already almost parallel.

## 4. Many clean patches with concentration, without assuming a quadratic-sized core

For each x with distance >2k from Z choose one of the grids in section 2, for example by any fixed ordering of its incident edges. Let N_delta be the number of rhombic faces with excess >delta. Then N_delta<=E/delta. A given such face can occur in chosen grids rooted at at most (4k+1)^2 sites, because one fixed corner of the face lies within 2k contact steps of every such root. The grids contain no repeated faces. Summing bad-cell counts over all roots and using (4k+1)^2<=25k^2, the number of roots with more than eta*k^2 bad cells is <=25E/(eta*delta). Combining both exclusions yields at least

    h - (2P_def+2t)(4k+1)^2 - 25E/(eta*delta)

distinct core sites that are corners of actual embedded k by k patches with the direction concentration property. In particular, conditional on h>=c D^2 along an unbounded sequence (c>0 fixed), taking k=floor(D^(1/4)), eta=delta=D^(-1/4) for sufficiently large D gives h-O(D^(3/2)) such roots. The patches grow in side length, the exceptional fraction of steps tends to zero, and the direction arc lengths tend to zero. The patches can overlap; no independent packing of them is claimed.

## 5. Scope

These are exact structural lemmas at the original coordinates, not a new-minimizer argument. The angle concentration is approximate and does NOT give an exact unit triangle, a bound on the full number of directions, or even constant steps along a patch. A lower bound h>=c D^2 remains unproved; the unconditional count can be vacuous for a thin core. The next obligation is to exploit the long, nearly parallel families to produce a genuine diameter-shortening deformation compatible with the surrounding active constraints, or strengthen the lattice exchange to force exact equality. No exclusion of the original >n/19 nonunit matching or root solution is claimed.
