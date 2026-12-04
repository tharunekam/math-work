# Root review of reconstruction and diameter restrictions

Root read the six source files bound by the adjacent receipt. These are ordinary mathematical statements, not additional Lean checks and not a proof of the original all-cardinality problem.

## Arbitrary core reconstruction

For a core with m sites and e of the d global distances, m>=2(d-e)+3 guarantees either three anchor distances already in the core palette or three equal anchor distances from a missing color. The first determines the omitted site by subtracting squared-distance equations; the second determines it as a circumcenter. Noncollinearity of the three anchors makes both two-variable systems invertible. A fixed affine basis of the core has Gram matrix in its squared-palette field, so every coordinate and every new squared length is rational over that field. The assertion concerns a fixed labeled equality pattern; a bare core and distance budget give a finite candidate list rather than one configuration.

For a minimum n=2d+2 counterexample, every d+2-site core satisfies the inequality by its hereditary half-distance bound, with both parities checked. At size d+1 there is at least one known anchor distance, and some two anchor distances coincide. If three known anchors or three same missing-color hits have not already determined the point, a known circle and an equal-hit bisector give degree at most two over the affine Gram field. Choose any one omitted site and adjoin its coordinates. The enlarged core now has d+2 sites and its palette lies in that degree-at-most-two field, so the first theorem recovers all remaining sites rationally over it. Thus the entire squared-palette field has degree at most two over the original d+1-core field. This improves the earlier compositum bound without asserting that the quadratic case cannot occur. It does not fix the original core's moduli.

## Angular contraction and sharp maximal degree

For 0<r<1, set c=(1-r^2)/2 and f(u)=acos(c+r cos u). Its argument remains strictly between -1 and 1. The derivative bound follows from

1-(c+r cos u)^2-r^2 sin(u)^2 = c(2-c-2r cos u) >= c(1-r)(3-r)/2 > 0.

Thus consecutive input angles spaced by theta have output separation strictly smaller than theta. If both outputs are on a theta-grid they coincide. At diameter degree d+1, the d internal chord values exhaust the palette and force an equally subdivided sixty-degree arc. Every further site would be strictly inside its unit circle, and the contraction would make it equidistant to all at least three arc sites, forcing the already present center. This proves the exact d+2-site classification, including d=2, without no-three-collinear in the necessity direction. The construction itself has no three collinear.

## Sparse arcs and the two-vertex cover

When 3k>=2d+5, the arc difference set satisfies |A-A|<=3k-4. The separately reviewed real version of Lev–Smeliansky puts its angles in a grid with M<=2g+1-k and h<=2g+2-2k missing positions. An off-bisector extra has k distinct pinned lengths. After deleting at most e=d-g exceptional colors, each retained consecutive grid run has at most one site by strict contraction. The count k<=h+2e+1 yields 3k<=2d+3, a contradiction. Hence every extra lies on a core bisector ray inside the same sixty-degree cone; the opposite ray exceeds the diameter. Two nonzero points of radii at most one in that cone are strictly closer than one if either radius is below one. Among unit sites only the extreme pair can be diametral. This gives a two-vertex cover and, by minimality, degree at most floor((2d+4)/3). Neither the general cover implication nor the sharp classification needs no-three-collinear; minimality uses the actual no-three-collinear target.

## Regular odd cycles and attachments

At fewer than m global distances an attachment to a regular odd m-gon is on a reflection axis. The diameter graph has no even cycle, so only the half-step ray opposite one polygon vertex is possible. Its radius is D-1<1. The contraction and the endpoint chord comparison put its h smaller cross distances strictly into the h gaps between successive regular-polygon chords; the only overlap is the diameter, giving m-1 lengths. Root checked the squared-length difference for two leaves: with b=pi/(2m), r=2 cos(b)-1 and v=j(2pi/m), its sign reduces to r sin(v-b/2)>sin(b/2). On the entire stated range the sine is at least sin(3b/2), and r sin(3b/2)/sin(b/2)=4 cos(b)^2-1>1, including m=3. The mutual leaf distance therefore lies in an additional unoccupied gap and raises the count to at least m.

## General diameter endpoints

Root checked the contiguous-neighbor-block argument using crossings in the strict hull. The bisector of each successive hull side has the required sign on the complementary arc, proving both monotone chains up to the nearest diameter neighbor. The identity a_x+b_x+deg_D(x)-1=m follows by counting the neighbor block. For an odd cycle, every outside edge touches it and all outside vertices have one cycle neighbor; otherwise an even cycle or an edge disjoint from an odd crossing cycle would occur. After taking all leaf parents, the remaining paths have a minimum cover of size floor(path-order/2). The displayed matching attains the same total, giving the exact cover formula and the two high-cover cases. These statements also allow diameter matchings and do not force a long cycle.

## Scope

These restrictions narrow the unresolved configurations but leave low-degree diameter matchings and short nonregular cycles. No original-target proof, checker verdict, prize registration or upstream acceptance follows.
