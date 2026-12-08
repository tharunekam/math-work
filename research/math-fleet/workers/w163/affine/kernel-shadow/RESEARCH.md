# Exterior-kernel shadow bounds and coordinate prolongation

W163 generation 16. Input: the exact arbitrary-dependency formula and two-extra theorem at d41fe51e9c57e39e52d0501dfc4c35bec6ac082a. This is research, not a completed Erdős 161(i) proof. All spaces are over F2. In particular the results below hold for arbitrary subspaces, not just quadratic pair-incidence spans.

## Notation and main statements

Let V have coordinate basis indexed by [r], H=exterior^2 V with edge basis E_ij and M=C(r,2). Let P <= H have dimension h, Q=P^perp in the coordinate dual, and d=hM-h(h+1)/2=dim(H wedge P). Let K=K3 direct sum K4 be the exterior-kernel space from dependency-code/RESEARCH.md: a generator for each triple is the sum of its three incident-edge pair bivectors; a generator for each four-set is the sum of its three disjoint-edge matchings. All generators have disjoint coordinate supports. Set

    I=dim(K intersect (H wedge P)).
    I4=dim(K4 intersect (H wedge P)), I3=I-I4.

Thus I3 is the dimension of the triangle-coefficient projection of the intersection, not necessarily the dimension of its pure triangle subspace. The prior exact compatibility rank is C(r,3)+d-I.

Use the edge order induced by vertex weights 2^i, and order triples and quadruples the same way (sum of distinct vertex weights). Leading coordinates of a subspace mean the pivot positions in descending leading-term elimination. Let A be the graph whose edges are NOT leading positions of Q, so |A|=h. Write B4(A) for the number of four-sets on which every one of the three perfect matchings has an edge of A.

For each vertex v let P_v be the coordinate projection of P to the star of v, b_v=dim P_v. Choose its leading positions using the neighbor order induced by vertex weights. Form a directed graph D with v->u iff the coordinate vu is a leading position of P_v. Let B3(D) count triples in which each vertex has an outgoing arc to another vertex of that triple.

**Exact shadow bounds.**

    I4 <= B4(A)
    I3 <= min(B3(D), floor(sum_v [C(r-1,2)-C(r-1-b_v,2)]/3)).
    I <= sum of these two bounds.

Here B4(A) is exactly the number of four-sets containing a triangle or a three-edge star of A. In particular

    B4(A) <= min(d/3, sum_v C(deg_A(v),3)+(r-3)*triangles(A)).
    B3(D) <= 2*r*h^2.

Two consequences:
* If 1<=h=o(r), then I=O(r*h^2)=o(d), so the rank increment over the pure simplex is (1-o(1))*d. This controls arbitrary sparse-dimensional incidence spans, even when every generator has full support.
* Uniformly for 1<=h<=M as r tends to infinity, I <= (2/3+o(1))*d, giving a rank increment at least (1/3-o(1))*d. If h/r tends to infinity, the stronger I <= (1/3+o(1))*d holds. These constants are not asserted sharp.

## Proof of the pure four-set shadow bound

The subspace H wedge P is the annihilator, under the exterior-coordinate pairing, of exterior^2 Q. Indeed, in bases adapted to P and its annihilator Q, it consists exactly of bivectors with zero block on the pair of quotient coordinates. Thus the pure K4 intersection is the space of four-set coefficient functionals vanishing on all products q wedge q' in exterior^4 V^*, with q,q' in Q <= exterior^2 V^*. The reason is that the pairing of a four-set generator against q wedge q' equals the coefficient of that four-set in the exterior product of the two degree-two forms: all three disjoint matchings contribute both orders. Terms with repeated indices vanish.

For every leading edge e of Q choose a row q_e having leading monomial e. If e,f are disjoint leading edges, q_e wedge q_f in exterior^4 V^* has leading monomial e union f. Indeed the weights add for disjoint products; every other pair of terms has strictly smaller combined weight, since at least one factor is strictly smaller than its own leading term, and products with repeated indices are zero. Hence the leading term cannot cancel. Distinct four-sets with a perfect matching of leading edges give independent products (their leading monomials are distinct). It follows that the dimension of the annihilator is at most the number B4(A) of remaining four-sets.

A four-set with no leading-edge matching has an A-edge chosen from each of the three matchings. Any two of the chosen edges meet, because two disjoint edges on four vertices are in the same matching. Three distinct pairwise intersecting edges are either a triangle or a star: if the first two share v, the third either contains v or joins their other endpoints. Conversely each such triple of edges intersects all three matchings. This proves the exact graph characterization. The union bound counting stars and triangles gives the second bound on B4. Also each bad four-set contributes three distinct unordered edge pairs with at least one edge in A. Such pairs from different four-sets are disjoint as counting objects, and the total number of all unordered pairs of edge coordinates with at least one in A is C(M,2)-C(M-h,2)=d. Thus 3 B4<=d.

## Proof of the triangle-projection shadow bound

For any k in K intersect (H wedge P), denote its triple coefficients by c_ijk. Fix v. Pair k against q wedge q' for q,q' in Q supported on the star of v. Four-set generators never contribute to this pairing: both edges in the star meet at v. A triple containing v contributes exactly its coefficient to the pair of other endpoints. Consequently the link bivector

    c_v = sum_{i<j, i,j!=v} c_vij e_i wedge e_j

lies in U_v wedge P_v, where U_v is the star coordinate space. Indeed Q intersect U_v is exactly the annihilator of P_v inside U_v^*, and we just proved vanishing on its exterior square. The space U_v wedge P_v has dimension C(r-1,2)-C(r-1-b_v,2). The triangle-coefficient projection T therefore has star projection of dimension at most that number. Every leading triple coordinate of T belongs to three star projections; each projection has rank at least the number of those leading coordinates contained in its star (restrict the corresponding triangular basis to those pivot columns). Sum over v to obtain the second bound.

For the first, we use an elementary triangular-basis observation. In a coordinate space U with ordered basis, extend a triangular basis of a subspace L (leading coordinates A_L) by the coordinate vectors at nonleading positions. These form a basis of U, with one leading coordinate per position. The wedge of any two different basis vectors has leading pair equal to their two leading coordinates under the additive monomial order: any alternative nonzero product has strictly smaller sum of weights. The wedges with at least one L-factor span U wedge L and have distinct leading pairs. Thus every leading pair of a nonzero member of U wedge L uses at least one position of A_L.

For any nonzero member c of T take its leading triple t. For each v in t the link c_v has leading pair t minus v, because deleting the common vertex subtracts the same weight from each term in that link. Since c_v lies in U_v wedge P_v, one of the two remaining vertices is a leading position of P_v. Therefore every vertex of t has an outgoing D-arc inside t. The leading triples of a triangular basis of T are distinct and all counted by B3(D).

Every digraph on three vertices with positive minimum outdegree has a directed three-cycle or a mutual pair and an arc from the third vertex to a member of that pair (follow outgoing edges). Conversely either pattern has positive minimum outdegree. At most r h^2 triples contain a directed three-cycle, by counting directed paths of length two whose closing edge exists. At most r h^2 triples contain a mutual pair with an incoming third vertex, by choosing its first arc u->v and then a mutual neighbor w of v. Both bounds use outdegree <= h; overcounting is harmless. This proves B3<=2 r h^2.

## Asymptotic consequences (explicit estimates)

For h<=r, the star count is at most C(h,3): three edges can form at most one three-edge star. The triangle count is at most (2h)^(3/2)/6 by the spectral identity 6*triangles=tr(A_adj^3) and the inequality sum |lambda|^3 <= (sum lambda^2)^(3/2)=(2h)^(3/2). For the sparse-dimensional consequence one may instead use triangles<=C(h,2)/3 (each triangle uses three unordered incident pairs). Thus I<=2 r h^2+C(h,3)+(r-3)C(h,2)/3=O(r h^2), giving I=o(d) for h=o(r).

To prove the uniform asymptotic statement, it suffices to consider any sequence r->infinity with h>=1 and pass to subsequences according to h/r. If h/r tends to infinity, use I4<=d/3 and I3<=C(r,3)=o(d), since d>=h(M-1)/2. If h=o(r), the previous result is stronger. For the remaining subsequences h is comparable to r, hence d=(1+o(1))*h*r^2/2.

If h<=r-1, the star-projection dimension bound gives

    I3 <= r/3 * (h(r-1)-h(h+1)/2).
    I4 <= h^3/6 + O(r*h^(3/2)).

Since h<=r, the negative term -r*h^2/6 absorbs h^3/6. Thus I<=(1/3+o(1))*h*r^2=(2/3+o(1))*d. If h>=r-1 and h=O(r), then I3<=C(r,3)<=h*r^2/6. For the stars of A, split vertices at degree r^(2/3). There are O(r^(1/3)) high vertices, so O(r^(2/3))=o(h) edges have both endpoints high. The sum of degrees of high vertices is at most h+o(h). Low vertices contribute at most r^(4/3)*2h=o(h*r^2) to the sum of cubed degrees; high vertices contribute at most r^2*(h+o(h)). Hence sum C(deg,3)<=(1/6+o(1))*h*r^2. The triangle term O(r*h^(3/2))=o(h*r^2). Again I<=(1/3+o(1))*h*r^2. These cases exhaust subsequences, proving the uniform bound. For h=0 there is no loss and the rank is exactly the simplex rank.

## Exact coordinate-support prolongation

Suppose P is supported only on edge coordinates of an s-element vertex subset S of [r], so P<=H_s=exterior^2(F2^S). Write I_s(P) for the same kernel intersection in that smaller coordinate space. Define

    L(P) = { omega in exterior^3(F2^S) :
             contraction_i(omega) in P for every i in S }.

Then the exact formula is

    I_r(P) = I_s(P) + (r-s)*dim L(P).
    dim L(P) <= (2h)^(3/2)/6.

To see this, in H_r wedge P every nonzero coordinate pair contains at least one edge internal to S. Every triangle generator meeting the outside has a term consisting of two noninternal edges (choose its two edges incident to an outside vertex). Every four-set generator with >=2 outside vertices has a matching of two noninternal edges (pair the two outside vertices with different other vertices). Their coefficients in the intersection must vanish, because generator supports are disjoint. The remaining generators are internal K_s and the quadruples consisting of a triple from S and a single outside vertex v. For fixed v, each term of such a generator pairs a cross edge vi with an internal edge jk. These coefficient blocks are disjoint for different cross edges. In the direct sum H_r=H_s direct sum H_outside, membership in H_r wedge P is exactly membership of the internal block in H_s wedge P and membership of every outside-edge coefficient in P. For fixed v, the coefficient on cross edge vi is the contraction_i of the triple coefficient form. This proves the displayed direct sum and dimension formula. For the bound on L(P), any nonzero omega has a leading triple whose three contractions each have a leading edge in the leading positions of P (deleting a fixed vertex preserves order). Thus every leading triple is a triangle of the graph of h leading edges of P. Use the same spectral triangle bound. For P=exterior^2(F2^S), all triple forms qualify and dim L=C(s,3), so the spectral coefficient is asymptotically attained in that family. This also explains why for h<=2 the loss stays constant under zero-coordinate extensions.

## Relevance and limitations

For an arbitrary restriction X, set P=span{p(x): x extra to an affine basis} as in the prior dependency-code theorem. The shadow bounds hold for every chosen affine coordinate basis (the numerical pivot graphs can depend on that choice), and P may contain arbitrarily many dependent pair-incidence vectors. The sparse-dimensional result proves that the near-maximal one-extra and two-extra rank phenomenon persists for h=o(r), without assuming any support restrictions. The exact support prolongation gives a direct formula for extending any fixed dependency pattern by independent unused coordinates.

In the ambient m-dimensional random quadratic template, a compatible restriction of affine dimension r and incidence dimension h has a witness consisting of an affine basis plus h extra points whose p(x) form a basis of P. There are at most 2^{m(r+1)+rh} ordered such witnesses. They impose exactly C(r,3)+d-I independent uniform parity constraints by the earlier exact rank formula. Therefore union bounds over witnesses, rather than over all subsets, can now use the deterministic graph-shadow bound or its asymptotic corollaries. This controls compatibility, not monochromaticity after arbitrary adaptive switches. In particular it does not resolve the dense low-affine-rank regime, or establish an unbounded log R3(k,k)/k^2 subsequence. No full root answer or original upstream claim is made.

The executable audit independently constructs the annihilator Q, evaluates every wedge pair in the K coefficient space, checks the projection dimensions and graph counts, and compares a subset of cases to direct polar-coordinate elimination. It also checks the coordinate-support formula on independent random subspaces. Finite local graph criteria have separate Lean helper candidates; the linear-algebra and asymptotic arguments are analytic, not kernel-formalized. Leading-term and spectral techniques are standard; external novelty of this application is unconfirmed.
