# A defect matching of more than n/6 edges

**Written proof, not kernel-checked (2026-12-07 UTC).** This improves the existing n/14 disjoint nonunit matching without converting approximate equality into exact equality.

Let A be an original triangle-free canonical optimum of n≥23801 sites, diameter D≥160, and let R=1+8/D≤21/20. Write G for its plane short-edge graph (distances at most R), H for the spanning subgraph of strictly nonunit short edges, and F for the family of actual bounded triangular faces of G. The earlier NEAR-FACE-PACKING and DEFECT-COVER-FAN arguments give |F|≥2e+4−4n>n+4, where e=|E(G)|; every F face contains an H edge. In particular no face is an exact unit triangle. All face and degree statements concern the original A. We prove

    6 ν(H) ≥ |F| ≥ 2e+4−4n > n+4,

where ν is maximum matching cardinality. The stronger coefficient comes from a geometric incidence bound on arbitrary finite subsets, followed by Tutte–Berge. This uses actual triangular faces, not the abstract indexed triple interface.

## Angular separation

At any site, two distinct short neighbors have radii a,b in [1,R] and mutual distance c≥1. The smaller angle θ between their rays satisfies cos θ≤(a²+b²−1)/(2ab). This last expression is increasing in each radius on [1,R] (its derivative with respect to a is (a²−b²+1)/(2a²b)>0 since R²<2; similarly for b). Thus cos θ≤1−1/(2R²) and sin(θ/2)≥1/(2R)≥10/21. Since sin(3π/20)≤3π/20<10/21 (use π<22/7), θ>3π/10, i.e. 54 degrees. In particular every cyclic gap between consecutive short-neighbor rays exceeds 54 degrees, and there are at most six neighbors.

## Finite subset incidence lemma

For any subset C of s≥2 sites let F_C be the triangular faces of G with at least two vertices in C. Then

    |F_C| ≤ 3s−3.

For v∈C write d(v) for the number of F_C faces containing v, and k(v) for the number of short neighbors of v in C. Every such face contains an edge from v to a vertex of C. Each edge is incident to at most two faces, so d(v)≤2k(v). Also d(v)≤6, because each actual incident triangle occupies a separate cyclic gap of the short-neighbor rays. Summing d(v) counts each F_C face at least twice.

If v is a vertex of the convex hull of C, the C-neighbor rays are contained in the hull's interior cone of angle α≤π (at a collinear endpoint take α=0). We have d(v)≤5. Indeed, if d(v)=6, the six short-neighbor rays have all six consecutive gaps occupied by F_C triangles. An arc of length at most π contains at most four of these six rays, since five rays in an arc span at least four gaps of more than 54 degrees each. The complementary open arc contains at least two consecutive rays, both outside the cone and hence outside C. Their gap cannot have an F_C triangle, a contradiction.

In addition, α≤108 degrees implies k(v)≤2 and hence d(v)≤4, while α≤54 degrees implies k(v)≤1 and d(v)≤2. These follow from the strict angular separation just proved. Thus the incidence deficit 6−d(v) is at least 1 at every convex hull vertex, at least 2 when α≤108 degrees, and at least 4 when α≤54 degrees.

For noncollinear C, let h be the number of vertices of its convex hull, using only true corners (collinear points on edges need not be counted). The sum of their angles is (h−2)·180 degrees.

* If h≥6, the total deficit is at least six.
* If h=5, some angle is at most 108 degrees by averaging, so the deficit is at least 4+2=6.
* If h=4 and at least two angles are at most 108 degrees, the deficit is at least 2+2+1+1=6. Otherwise at least three angles exceed 108 degrees, and the remaining angle is less than 36 degrees (four such angles are impossible); its deficit is at least four, and the other three each contribute at least one.
* If h=3 and every angle is at most 108 degrees, each contributes at least two. Otherwise one angle exceeds 108 degrees, and the other two sum to less than 72 degrees; one is below 36 degrees, so its deficit is at least four, while the other two contribute at least one each.

For collinear C with s≥2, the two endpoints have α=0 and each contributes at least four. Consequently in every case sum_{v∈C}(6−d(v))≥6, and 2|F_C|≤sum d(v)≤6s−6. For s=1 the family is empty.

## Matching

Use the classical Tutte–Berge formula for finite simple undirected H: there is X⊆A such that, with C ranging over connected components of the induced graph H−X,

    ν(H) = |X| + Σ_C floor(|C|/2).

Equivalently choose a maximizing set for odd(H−X)−|X| in the usual deficiency formula. Faces meeting X number at most 6|X| by the degree-six incidence bound. Every remaining face has an H edge whose endpoints lie in a single C. If it has multiple H edges, they share a vertex because the face is triangular, and their components agree. Assign each such face to that component. Each assigned face belongs to F_C, so the preceding incidence lemma gives at most 3|C|−3 assigned faces (also zero for a singleton). For even |C| this is at most 6 floor(|C|/2), and for odd |C| it equals that number. Thus

    |F| ≤ 6|X| + Σ_C 6 floor(|C|/2) = 6ν(H).

All edges in this matching have lengths s in (1,1+8/D]. Hence for every positive integer q<D²/(16D+64), every matching edge simultaneously has q s² strictly between q and q+1, so no such q can quantize its squared length. This is a stronger original-placement obstruction than the n/14 development result or the n/19 older result. It also implies any vertex cover of H has size > (n+4)/6, but the previous n/5 written cover theorem is stronger for covers.

## Limitations and next proof interfaces

The new ingredients are the finite subset face bound and a Tutte–Berge application. They have not been Lean compiled, and no native acceptance is claimed. The geometric interface must build actual bounded triangular faces and cyclic incident rays, use the minimum angular gap, and prove the hull angle sum. The indexed triple interface alone does not encode the geometry. The matching formula also needs a formal source or independent proof. The earlier n/14 and n/19 native jobs remain distinct.

This proves a stronger necessary condition, not a solution of Erdős 99. The known local-minimum ring-and-core constructions are compatible with extensive matchings of nonunit near edges. To settle the exact universal target one must still contradict such a matching using global fixed-cardinality minimality (e.g. a strict replacement) or find exact triangles by another route. No approximate-to-exact inference is made.
