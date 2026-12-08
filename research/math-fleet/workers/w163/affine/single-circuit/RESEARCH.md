# Exact rank of one affine dependency in quadratic Plücker templates

W163, generation 15. This is a research theorem, not a solution of the prize root. It continues the quadratic-template and periodic-cylinder handoffs, and the correlated-simplex worker checkpoint 9170e03c1623d7e280057737fd3d70969bf149de. All vector spaces and coefficients below are over F2.

## Statement

Let A be any set of r+2 distinct points with affine span dimension r (r>=2). For a uniformly random Boolean polynomial Q of degree at most 2 on the coordinates of exterior^2 V, define a triple sign Q((x+y) wedge (x+z)). The tetrahedron parity constraints on A have **exact rank C(r,3)+C(r,2)-1 = C(r+1,3)-1**. In particular the probability of compatibility is exactly 2^(-C(r+1,3)+1), regardless of the size of its unique affine circuit. This remains valid in any larger ambient space, since all alternating polar forms on the exterior square of the r-dimensional span extend to the ambient exterior square.

Compatibility here means vanishing parity on every tetrahedron; it is necessary for being monochromatic after ANY pair switch. It does not assert monochromaticity.

## Proof

Choose and translate an affine basis to 0,e_1,...,e_r. The extra point is x=sum_(a in S) e_a for S of size w>=2. Write E_ij=e_i wedge e_j=E_ji for distinct indices. Let B be the alternating polar form of Q. Every alternating B is attainable (choose the off-diagonal quadratic coefficients arbitrarily); affine and constant terms of Q do not enter parity. The anchored tetrahedron row on 0,u,v,z is

    T(u,v,z)=B(u wedge v,u wedge z)+B(u wedge v,v wedge z)+B(u wedge z,v wedge z).

All unanchored tetrahedra follow by summing their four anchored tetrahedra, by cancellation of every internal triple twice. For 0 and three basis vectors i,j,a the equation is

    C_ija = B(E_ij,E_ia)+B(E_ij,E_ja)+B(E_ia,E_ja)=0.

These C(r,3) rows have disjoint coordinate supports and are independent. Work in the row space modulo their span. In particular on each triple of indices the three shared-index coordinates have exactly one relation, their sum is zero; disjoint-index coordinates have no relation in this quotient (we work in the full polar form, not a choice of four-form gauge).

For each unordered pair i,j set p=E_ij, U=S minus {i,j}, A_i=sum_(a in U) E_ia, A_j=sum_(a in U) E_ja, and s_i=1_(i in S), s_j=1_(j in S). Substituting u=e_i,v=e_j,z=x gives q=s_j p+A_i, z'=s_i p+A_j and

    T_ij=(1+s_i)B(p,A_i)+(1+s_j)B(p,A_j)+B(A_i,A_j).
    T_ij mod C = s_i sum_(a in U) B(p,E_ia)
                 +s_j sum_(a in U) B(p,E_ja)
                 +sum_(a,b in U, a!=b) B(E_ia,E_jb).        (1)

Indeed the a=b terms of B(A_i,A_j) are replaced using C_ija=0. Thus every off-diagonal term in (1) uses four distinct indices.

We show the only relation among the C(r,2) T_ij rows in the quotient is the sum of rows with both i,j in S.

* If i,j are both outside S, the row has no shared-index part and contains a nonzero disjoint coordinate B(E_ia,E_jb) for any two distinct a,b in S. Among all rows, a coordinate using precisely those two outside indices can occur only in this row. Thus its coefficient in a relation is zero.
* Fix j outside S and distinct i,a in S. Project onto the two-dimensional shared-index quotient for {i,a,j}. Only mixed rows T_ij and T_aj contribute after excluding the outside rows. Their contributions are B(E_ij,E_ia) and B(E_aj,E_ai), respectively. These are two distinct independent generators of the quotient. Therefore both coefficients vanish. As w>=2, all mixed row coefficients vanish.
* The remaining rows are T_ij with i,j in S. For any triple i,j,a in S, (1) shows the three rows indexed by its edges contribute the three shared-index generators (the row on ij contributes the generator at a, and cyclically). Hence their coefficients must be equal, since the unique relation among those three generators is their sum. If w>=3 all pair coefficients in S must be equal, because the edge set of the complete graph is connected under adjacency by triangles. If w=2 only one row remains, so the same conclusion is automatic.

Finally the sum of all inside rows vanishes in the quotient. Their shared-index coordinates cancel modulo C, triple by triple. For each disjoint-index coordinate on a four-set in S, its two edges form a matching. The coordinate occurs once for each choice of an inside row edge joining one endpoint of each of these two matching edges, hence exactly four times, and cancels. Equivalently the exact equality in the raw polar row space is

    sum_(i<j in S) T_ij = sum_(i<j<a in S) C_ija.

For w=2 this is just the affine-plane tetrahedron identity. The unique nonzero relation has now been exhibited, proving the rank of the added rows is C(r,2)-1. Adding the independent simplex equations proves the theorem. Q has independent fair quadratic coefficients, so rank yields the asserted exact probability. All steps are invariant under the choice of affine basis.

## Consequence near the maximal compatible affine rank

In ambient F2^m, count ordered affine bases of r+1 points by at most 2^(m(r+1)), and extra points in the span by at most 2^r. The probability of existence of any compatible non-simplex set of affine dimension exactly r is at most

    2^(m(r+1)+r+1-C(r+1,3)).

In particular let r0 be the smallest integer >=2 with r0(r0-1)>=6m+12. For r>=r0 the exponent is at most -(r+1). A union bound gives probability at most 2^(-r0) of ANY compatible nonsimplex of affine dimension >=r0. The basic simplex first-moment bound instead excludes dimension r when C(r,3) exceeds m(r+1), whose continuous threshold is sqrt(6m)+2+o(1). The added-point rank gives a sharper structural obstruction at sqrt(6m)+1/2+O(1), uniformly over adaptive switches. It does not imply the maximal compatible cardinality is O(sqrt(m)) because lower-dimensional restrictions may have many extra points. That is the important next regime.

## Two extra points: precise conjectural continuation

The accompanying audit exhausts every pair of distinct additional points in coordinate dimensions 2 through 6. It suggests a rank theorem for r+3 points: rank C(r,3)+2 C(r,2)-3, except when the three nonzero affine dependencies all have circuit-size 4, when the rank is one smaller. In the latter case the dependency support is a doubled affine triangle (six points spanning dimension three), consistent with the existing cylinder formula. In all these tests, rows on 0,e_i,x,y add no rank beyond the separate one-extra rows. This is a conjecture only; no proof is claimed for two extras. Prove this or use larger affine-dependency codes to control the lower-dimensional dense regime.

The audit computes full polar coordinate rows directly, checks the exact displayed raw relation, the row expansion, and rank for every extra point through dimension eight, then probes the two-extra conjecture. This is independent finite corroboration, not a substitute for the analytic proof. No official root checker or new-credit claim; external novelty of the research theorem is unconfirmed.
