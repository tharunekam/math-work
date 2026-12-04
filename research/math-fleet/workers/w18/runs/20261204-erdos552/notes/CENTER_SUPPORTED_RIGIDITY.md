# Center-supported repairs of a near-square polarity graph are geometrically rigid

2026-12-04 UTC, w18 generation 3. Paper proof with independently implemented exact finite checks. Not a root proof or a new Lean certificate.

## Result

For a binary field of order q, use the polarity deletion graph G of SAME_ORDER_REPAIR_LOCALIZATION.md: the projective plane PG(2,q) with form B((x,y,z),(X,Y,Z))=xX+yZ+zY; remove D=L union {p}, where p=(1,1,0), L=p^perp={x=z}. Its order is q²−1 and minimum degree q−1, with exactly q absolute points of degree q−1 and the other vertices of degree q.

Let H be any C4-free graph on the same labels, of minimum degree at least q−1. Suppose there exists a t-element vertex set U meeting every edge of the symmetric difference of G and H. There is no bound on edit degree at those centers. If t>=1 and

    q > 4t+5,

then, fixing all vertices outside U, H embeds as a spanning subgraph of an induced subgraph of the original projective polarity graph P obtained by replacing at most t of the deleted points. If H is saturated, it is exactly that induced subgraph under the embedding. This works with arbitrary relabeling of H; it is not a statement that every C4-free graph embeds in a plane.

Two quantitative consequences:
* H has at least q−2t vertices of degree q−1. In particular every comparison of G with a q-regular competitor requires a vertex cover of the edit graph of size at least ceil((q−5)/4), even allowing arbitrary relabelings. The case t=0 is immediate from G itself.
* Let k<=t be the number of genuinely restored deleted points. The edge gain is at most k+ex(k,C4), hence at most k+k(1+sqrt(4k−3))/4 for k>=1, and nonpositive for k=0. Reaching an edge gain q/2 therefore requires Omega(q^(2/3)) centers. The explicit q-regular competitor gains q/2 edges; the stronger linear bound applies to that competitor.

The previous theorem concerned low edit DEGREE with a potentially large support. This result instead allows arbitrarily large edits at each center and restricts their NUMBER, up to a positive linear fraction of q. It shows the bounded-center search is confined to a geometric deletion-set optimization, even after arbitrary relabeling. It does not classify global constrained maximizers.

## 1. A finite-linear-space counting lemma

Let X be a noncollinear set of m points of a projective plane. Its distinct secant lines number at least m. Indeed, for its point-by-secant incidence matrix C over the reals, CC^T=J+diag(r_x−1), where r_x is the number of secants through x. Each r_x>=2 (otherwise all other points lie on the same line through x). Thus CC^T is positive definite, so rank C=m and C has at least m columns. This is an elementary rank proof of the needed de Bruijn–Erdos inequality, not a projective-plane existence assumption.

Now fix a pencil of lines through p and a family of h>=2 other lines. Suppose X avoids p and every pair of X has its joining line in this union. Then either X is collinear or |X|<=2h.

To prove this, let g be the number of nonempty pencil groups on X. If g=1, X is collinear. If g=2, g<=h. If g>=3 and X is noncollinear, there is a noncollinear transversal choosing one point from each group: otherwise fix points from two different groups and choose a third, then vary the representatives. All points of the third and remaining groups must lie on the fixed joining line, which is not a pencil line and meets each group once. Varying the first two representatives with a third fixed then puts all of X on that same line, a contradiction. The noncollinear transversal has at least g secants by the first paragraph, all nonpencil, so g<=h. The entire noncollinear X has at most g+h possible secants, and hence m<=g+h<=2h. This argument yields a linear bound instead of the weaker quadratic bound from counting all lines through a single point.

## 2. The large-defect-clique theorem

Let W=V(G) minus U, so H[W]=P[W]. The missing point set in the full plane is S=D union U. Its polar lines form a pencil at p (the polar lines of all points on L), plus h=t+1 further lines (L itself and the t polars of U). A point of W lies on at most t+2 of these allowed lines.

Fix any clique Q of size >=q−t in the zero-codegree graph of P[W]. Such a clique is exactly the constraint on the outside neighborhood of any replacement center in H. For every pair x,y in Q, their unique full-plane polar intersection c belongs to S or equals an endpoint. If c belongs to S, their joining line is an allowed line. If c equals an endpoint, the endpoint is absolute and adjacent in P to the other point. In particular all pairs of nonabsolute points have allowed joining lines.

The absolute points form A0={x=0}, with pole p0=(1,0,0). Distinct absolute points share the common neighbor p0 in P. If p0 belongs to W, Q has at most one absolute point. If Q has at least two absolute points, p0 belongs to S and A0 is an allowed line. Every nonabsolute point other than p0 has exactly one absolute neighbor, because its polar is a line other than A0.

If the number of nonabsolute points of Q exceeds 2t+2, Section 1 forces them onto a single allowed line. If instead the number of absolute points exceeds t+3, those absolute points lie on the allowed line A0. At least one of these alternatives holds: otherwise |Q|<=3t+5, contradicting |Q|>=q−t>3t+5. Either way we obtain a subset Q0 of Q on one allowed line ell with |Q0|>t+3 (use t>=1).

Suppose z in Q lies outside ell. At most t+2 of its joining lines with Q0 are allowed lines, each meeting ell in at most one point. The only other possibility for a pair is the absolute-endpoint exception. If Q0 is nonabsolute and z is absolute, the exceptional points are on z^perp, which contains z and is not ell; thus at most one. If Q0 is nonabsolute and z is nonabsolute there are none. If Q0 is absolute, then z must be nonabsolute and cannot be p0: ell=A0 is allowed, so its unique pole p0 is in S rather than W. Thus there is at most one exceptional pair again. We get |Q0|<=t+3, a contradiction. Therefore every such Q is contained in a single allowed line. The line is unique since Q has at least two distinct points.

## 3. Embedding the centers, including all center-to-center edges

Every center u in U has at least q−1−(t−1)=q−t neighbors Q_u in W. C4-freeness forces Q_u to be a clique of the preceding type. Map u to the pole a_u in S of its unique containing line. Two centers cannot map to the same pole: their outside neighborhoods would share at least 2(q−t)−(q+1)=q−2t−1>=2 points, forming a C4. Thus the map is injective and preserves center-outside edges.

It remains to check edges between two centers. Suppose u,v are adjacent in H but their distinct images a,b are not adjacent in P. Then b is not on a^perp. For each y in Q_v subset b^perp, consider w=y^perp intersect a^perp. It is a unique point since y is outside S. As y varies over b^perp, these w are distinct: two coincident images would imply w^perp=b^perp, hence w=b, contradicting b not on a^perp. At most (q+1)−|Q_u|<=t+1 images miss Q_u. At most one image equals y, since such a y is on both distinct lines. As |Q_v|>=q−t>t+2, some y,w are distinct and w belongs to Q_u. They are outside vertices adjacent in P[W]=H[W]. Thus u,v,y,w form a C4 in H, a contradiction. Every edge between centers is therefore preserved by the embedding.

The image Z of U is a t-element subset of S. H is a spanning subgraph of P restricted to W union Z, i.e. P minus D', where D'=S minus Z has size |D|. If H is saturated then it equals this induced graph under the map, since every omitted edge could otherwise be added while retaining C4-freeness. If H is not saturated, its edge count and degrees are bounded above by those of that induced graph.

## 4. Consequences for edge-count maximization

The original p cannot be restored: its entire P-neighborhood is L, disjoint from W, so its H degree would be at most t−1<q−1. Thus the restored points R=Z intersect D lie in L, and k=|R| equals the number of newly deleted points T=U minus Z. Each old retained point has exactly one P-neighbor in L and none at p. Each new deleted point in T consequently contributes at most one edge to D minus R. Removing R from D loses at least k edges to p, while adding T creates at most k such cross edges plus e_P(T) internal edges. Hence

    e_P(D')−e_P(D) <= e_P(T).

The formula e(P minus D)=e(P)−sum_(x in D)deg_P(x)+e_P(D) now gives

    e(H)−e(G) <= sum_(x in R)deg_P(x)−sum_(x in T)deg_P(x)+e_P(D')−e_P(D)
              <= k+e_P(T),

since P-degrees lie in {q,q+1}. The elementary C4-free pair count on T gives the explicit bound stated above. In particular k=o(q^(2/3)) gives gain o(q), even when the center edits are unbounded; if the theorem's range fails then t is already Omega(q), which is stronger than the required lower bound.

For the stronger degree-class result, the original q absolute vertices are distinct points of A0 outside D; at least q−t still belong to W. Their polar lines pass through p0, and p0 is not on L. Hence their unique L-neighbors are distinct. Restoring at most t points of L can compensate for at most t of those retained absolute vertices. Every other such vertex still misses at least one neighbor in its full P-degree q, so has degree <=q−1 in the induced host and degree exactly q−1 in H by the minimum degree constraint. There are at least q−2t such vertices. In particular, if H is q-regular and t>0, the assumption q>4t+5 would give a contradiction. The conclusion is invariant under arbitrary relabeling: the definition of the support U is just a vertex cover of the symmetric difference after the chosen relabeling.

## 5. Independent finite checks, scope, and next step

The independent Python program experiments/check_center_rigidity.py constructs the full binary projective geometry from finite-field arithmetic, then forms the actual zero-codegree graph by common-neighbor counts after deleting the centers. For seven deterministic center sets at q=16,32 (including the pole, absolute-only and random cases, up to six centers), an exact pivoted Bron–Kerbosch enumeration with only a size bound checks every maximal clique of size >=q−t against the allowed polar lines. Every such clique lies on exactly one allowed line. A separate matching check for every eligible nonadjacent pair of poles verifies that every two outside neighborhoods of the requisite size must contain a forbidden cross edge if the corresponding centers were joined. These are finite sanity checks independent of the rank proof. The script also directly checks the distinct L-neighbor property of the q retained absolute points. All assertions passed.

Source SHA256: 023e17cc24f99a6290e5f55680f4f9b498c7fa3aabd80c3812385bd19431a126.
Raw output SHA256: f3c516ae0756b1d59e13edfcef0991354ee42649a87de0780ad2b359b852b42e.
Reproduce from the run directory with python3 experiments/check_center_rigidity.py. The exact stdout is experiments/center-rigidity-checks.json. No external independent agent or new Lean checker was available for this result; the proof was checked separately from the finite algorithm. All eight previous Lean source hashes are unchanged.

This theorem describes repairs of this particular explicit family, not arbitrary near-square graphs. It does not establish geometric structure of a genuine global constrained maximizer. The earlier two-center positive exchange remains consistent with the geometric embedding conclusion. A useful next mathematical direction is optimization over the induced polarity hosts where the theorem reduces the bounded-center problem, then comparison with unrestricted many-center trades; it must not be mistaken for the arbitrary fixed-loss all-orders obstruction. Independent graph constructions, general covers, and large-scale rewiring are still unexcluded. The full root remains open in this research.
