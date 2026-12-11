# Simultaneous flat-strip budget for original diameter edges

2026-12-11 UTC; w57 generation 3. Written argument, not independently reviewed or fully Lean-verified. Strengthens FLAT-STRIP-TERMINAL-BOUND.md and FLAT-STRIP-DIAMETER-EDGE-BOUND.md using the shared isoperimetric deficit and support derivative energy, rather than summing the individual-strip bounds. Inputs: DIAMETER-STAR-CUBIC-BUDGET.md; distinct oriented diameter displacement separation in DIAMETER-COUNT.md. Original coordinates and true fixed-cardinality global optimality throughout.

For every original optimizer with D>=1600, put delta=sqrt(3)/2 and center its convex hull K at the first-harmonic center. Write P, a for perimeter and area. The earlier estimates give
    P<=pi D, I(K)=P^2/(4 pi)-a<=B(D)=delta*(pi D/2+1),
    h(theta)>=D/3, E=integral(h')^2<=4 pi D/3,
    sum_terminal (d_p-1)^3<=36 pi^3 D^2.
Here d_p denotes degree in the ORIGINAL diameter graph. The new conclusion, for a union U of J>=1 strips of uniformly bounded width H, is
    number of original diameter edges meeting U = O_H(D^(2/3)*J^(2/3)+J).
In particular any J=o(sqrt(D)) such strips meet only o(D) original diameter edges. This improves the earlier J=o(D^(1/3)) direct individual-strip summation. The result counts edges, not merely sites, and makes no restriction on intersections of strips or their locations or orientations.

## 1. Partition the boundary into strip arcs with monotone longitudinal projections

Each strip intersects the boundary of K in at most two connected circular arcs (including singleton arcs). For fixed H and D large, the entire boundary cannot lie inside one strip, since a>=pi D^2/4-B(D) and any strip of width H cuts area at most HD. Overlay the at most 4J arc endpoints on the boundary circle. In each consecutive open boundary interval covered by U, choose ONE covering strip. Its closure lies in the chosen closed strip. A singleton component is recorded as an endpoint. This represents U intersect boundary(K) by at most 4J closed arcs with disjoint relative interiors, plus at most 4J endpoint points. For each arc, split further at the minimum and maximum longitudinal projection of K for its chosen strip, selecting one point in each supporting face if nonunique. On each of the two complementary convex boundary chains the longitudinal projection is monotone, including the supporting segments at extrema. Thus at most three pieces per arc suffice; split points may be shared but relative interiors are disjoint. Allow at most three additional splits to ensure three noncollinear boundary endpoints (or add points from uncovered parts of the boundary), which exist since K has positive area. All pieces have disjoint relative interiors, each is in its assigned strip and longitudinal projection is monotone; there are m<=12J+3 pieces and O(J) recorded endpoints. Denote chord lengths L_i, arc lengths b_i and widths h_i<=H. Zero-length arcs need no chord and are counted only as endpoints.

## 2. Simultaneous cap truncation

Form the convex polygon Q with the chosen arc endpoints as vertices in cyclic order, together with original hull vertices in the uncovered boundary portions; include the extra boundary points just chosen. Equivalently replace each selected arc by its chord and keep the remaining boundary. Collinear subdivisions are allowed. Each chord is an edge of this polygon (possibly a subdivided edge) because no other selected vertex lies in the relative interior of its original arc. The removed cap for arc i is in a rectangle of transverse width h_i and longitudinal width at most L_i, by monotonicity of projection. Its area is <=h_i L_i. Convexity ensures all removed regions are contained in the union of these caps. The polygon has positive area by the three noncollinear endpoints. Since sum L_i<=sum b_i<=P,
    area(Q)>=a-H P,
    I(Q)<=I(K)+H P<=B(D)+H pi D.
The parabolic bulge inequality from FLAT-STRIP-TERMINAL-BOUND.md applied to Q now gives the SHARED budget
    sum_i L_i^3 <= 16D*(B(D)+H pi D).
It is independent of J, unlike bounding each cap area by HD separately.

Holder yields
    sum_i L_i <= m^(2/3) [16D*(B(D)+H pi D)]^(1/3).
Each arc is a convex boundary chain in a rectangle of sides at most L_i and H. Its arclength b_i is at most 2(L_i+H): take the convex hull of the arc, whose boundary includes the chain (with its chord) and whose perimeter is bounded by that of the rectangle. The collinear case is immediate. Consequently
    B_U:=sum_i b_i <= 2mH+2m^(2/3)[16D*(B(D)+H pi D)]^(1/3).
Original sites on each arc in boundary order are one-separated, so their count is at most 1+b_i; recorded endpoints cost O(J) additional sites. This proves the same O_H(D^(2/3) J^(2/3)+J) bound on original boundary sites. It is not yet sufficient to count diameter edges, since the degrees of individual terminals are not uniformly bounded.

## 3. Shared local normal-energy estimate

For each nondegenerate arc i, let I_i be its open interval of outward supporting normals, excluding the endpoint cones. More explicitly use the outgoing tangent normal at the first endpoint and incoming tangent normal at the last endpoint in counterclockwise order. The interval contains the entire open normal cone of every strict hull vertex in the relative interior of that arc. If the arc is straight, the interval has length zero and there is no such vertex. These open intervals have disjoint interiors by convexity. Their lengths are beta_i<=2 pi. At ordinary points h''=-h; at edge normals h' jumps upward by the edge length. The sum of jumps inside I_i is at most b_i: the corresponding original hull edges are wholly internal to the arc, and normals of cut endpoint edges are not in the open interval. Thus for differentiable s<t in I_i,
    h'(t)-h'(s) <= b_i -(D/3)(t-s).

If beta_i <= 12 b_i/D, charge this angular interval to physical boundary length. Otherwise b_i<D beta_i/12. For differentiable s in the first quarter and t in the last quarter, t-s>=beta_i/2 and therefore
    h'(t)-h'(s) <= -D beta_i/12.
If every differentiable s in the first quarter has h'(s)>=D beta_i/24, integrate its squared derivative there. If not, choose one such s with h'(s)<D beta_i/24; every differentiable t in the last quarter then has h'(t)<-D beta_i/24, and integrate there instead. In either case the local energy E_i=integral_{I_i}(h')^2 satisfies
    E_i >= D^2 beta_i^3/2304.
With the empty-interval case included, this proves
    beta_i <= 12 b_i/D + (2304 E_i/D^2)^(1/3).
The intervals are disjoint and sum E_i<=E, so Holder gives
    D sum_i beta_i <= 12 B_U + (2304 D E)^(1/3)*m^(2/3).

## 4. Count original diameter edges, including endpoints

Every original diameter endpoint p is a strict hull vertex. For an ordered original diameter (p,q), its direction (p-q)/D is in p's open normal cone (strict exposing inequality). The oriented displacement vectors are distinct and one-separated, as established in DIAMETER-COUNT.md; consecutive directions in any ordinary angular interval of length beta have arc-length gaps >=1 on the radius-D circle. So the number of oriented original diameters whose start site lies in a relative interior of one chosen boundary arc is <=m+D sum beta_i. Count each unordered edge touching such a start site by one of its orientations. For the O(J) recorded endpoint sites, write c for the number that are actual original diameter terminals. The prior shared degree cube bound gives
    sum_endpoint d_p <= c + (36 pi^3)^(1/3) D^(2/3) c^(2/3).
All edge counts may overcount without harm. Combining the estimates proves the asserted O_H(D^(2/3) J^(2/3)+J) bound. For any sequence J=o(sqrt(D)) and uniformly bounded H, this is o(D). It follows using the verified triangle-free chord lower bound that deleting ALL original sites lying in these strips leaves at least D-o(D) original diameter edges intact. This is an obstruction to a patch-exchange strategy that addresses only thin supporting chains, even a growing sub-square-root number of chains. It does not bound the original near-nonunit matching, does not exclude an internal near-grid or arbitrary boundary deformation, and does not establish the unrestricted exact triangle.

## Next step

Combine shared strip and normal-energy budgets with the split-exterior track incidence theorem: if a family of near-rhombus grids is to account for a positive fraction of original diameter constraints via thin boundary chains, it must use at least order sqrt(D) independently located or directed strips (or widths growing with D). Seek a contradiction with global track/motif complexity in a genuinely supported subclass. No full root proof or new native acceptance asserted here.
