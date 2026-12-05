# A triangle-free finite geometry example for the spectral conditions

For each odd prime power q, work in PG(2,q) with the ordinary dot product. Write Q(v)=v·v and χ for the quadratic character (χ(0)=0). A point [v] belongs to X when χ(Q(v))=−1. Join two members of X exactly when orthogonal. These graphs belong to the classical triangle-free induced orthogonal polarity constructions of Parsons. The calculation here identifies the internal pentagon load relevant to the present reduction and gives a direct independent set inside the chosen point type when q is a square.

Loucks and Timmons discuss the triangle-free induced-subgraph problem and the constructions of Parsons. [Loucks and Timmons, *Triangle-free induced subgraphs of polarity graphs*](https://arxiv.org/abs/1703.06347).

Mubayi and Williford treat independence in the ambient orthogonal-polarity graph. The construction below explicitly enforces the nonsquare norm constraint. [Mubayi and Williford, *On the independence number of the Erdős–Rényi and projective norm graphs and a related hypergraph*](https://doi.org/10.1002/jgt.20251).

## Degrees, girth, symmetry and spectrum

Let h=χ(−1). The graph has N=q(q−h)/2 vertices and degree d=(q+h)/2. For b≠0, Σ_y χ(y²+b)=−1: the relation z²−y²=b has q−1 solutions counted both by (z−y)(z+y)=b and by summing 1+χ(y²+b). For b=0 the sum is q−1. On the chart [1,x,y], summing first over y gives total character qh, since 1+x² vanishes on 1+h values of x. The chart [0,1,y] contributes −1, and [0,0,1] contributes 1. The number of isotropic points on these charts is respectively q−h, 1+h, 0, proving the order formula.

For a point [v]∈X, the nondegenerate binary form on v-perp has determinant of nonsquare class, by taking determinants in an orthogonal basis beginning with v. Diagonalize that binary form. The character sum on its projective line is zero by the same identity for b≠0; the point at infinity cancels the affine sum. Its isotropic line count is 1+χ(−det)=1−h. Thus precisely (q+h)/2 perpendicular lines have nonsquare norm. There are no loops. Two different projective points have a unique common perpendicular, so a four-cycle is impossible. Three pairwise orthogonal nonsquare-norm vectors would give a diagonal Gram matrix with nonsquare determinant, whereas this determinant is the square of the determinant of their coordinate matrix. Hence no triangle exists.

The graph is transitive on ordered edges. Normalize each of the two perpendicular representatives u,v to the same chosen nonsquare norm c. The three vectors u,v,u×v form a basis with diagonal Gram matrix (c,c,c²); the linear map taking one such ordered basis to another preserves the dot product.

On all projective points, include incidence loops and let B be the symmetric orthogonality matrix. Uniqueness of the common perpendicular gives B²=qI+J. Let A be the ordinary adjacency matrix on X. If f sums to zero on X, extend it by zero. Then ||Af||²≤||Bf||²=q||f||². Every nonprincipal eigenvalue of A therefore has absolute value at most √q. For large q both normalized spectral gaps are at least 1−√q/d.

## Every edge is internally supported

All closed walks of length five in this graph are pentagons, since no triangle or loop exists. Thus tr(A⁵)=10P, where P counts pentagons, and spectral summation yields

    |10P−d⁵| ≤ (N−1) q^(5/2).

By edge transitivity every edge has the same internal pentagon load ℓ. As 5P=Ndℓ/2,

    ℓ = d⁴/N + O(q^(3/2)) = (1+O(q^(−1/2))) d⁴/N.

In particular ℓ=Θ(q²)=Θ(N) for large q, and the maximum, average and largest minimum internal edge loads all coincide with ℓ. On the other hand the eigenvalue bound gives α≤N√q/(d+√q)=O(q^(3/2)): apply the adjacency quadratic form to an independent set indicator after subtracting its mean. Consequently χ(G)≥c√q. These conclusions hold simultaneously in a single triangle-free connected graph with two-sided normalized gap tending to one.

## A constructive independent set in the nonsquare part

Suppose q=s² for an odd prime power s. Consider candidates [1,x,y] with x∈F_s, y∈F_q*. Pair each coset C of F_s* in F_q* with C^(-1). The cyclic quotient has even order s+1 and exactly two self-inverse cosets. Drop those two. From any remaining inverse pair, take whichever coset supplies more nonsquare-norm candidates, and take all its eligible candidates. For two chosen points the product yy' cannot belong to F_s, even when their two cosets are the same. Since 1+xx' belongs to F_s, their dot product 1+xx'+yy' is nonzero. This proves independence within X.

There are at most two x with 1+x²=0. For every other x in F_s, the nonzero element −(1+x²) is a square in F_q. The quadratic character identity above, together with the two roots of y²+(1+x²)=0, gives exactly (q−1)/2 eligible y in F_q. Here y=0 is ineligible since 1+x²∈F_s*. Dropping the two self-inverse cosets costs at most 2(s−1) candidates per x; retaining the heavier side in each inverse pair keeps at least half of the remainder. Hence for s≥5,

    α(G) ≥ (s−2)(s−1)(s−3)/4.

Together with the spectral upper bound, this gives α(G)=Θ(q^(3/2)) while κ(G)=Θ(q²), i.e. κ=Θ(α^(4/3)) along square q. It excludes any universal exponent for κ below 4/3 on the triangle-free class. It also shows explicitly that large internal pentagon load, a large chromatic number and a spectral gap tending to one all coexist with a polynomially larger-than-square-root independent set. The source of that independent set here is the subfield and inverse-coset structure. The argument does not supply such a set in an arbitrary graph or a counterexample to Erdős 159.

## Finite replay

Run `node pentagon_spectral_polarity_check.js` to reproduce `pentagon_spectral_polarity_results.json`. Ten fields are checked, including F₉, F₂₅ and F₄₉. For every pair of selected points, incidence enumeration verifies the ambient Gram identity. Exact second-sphere intersections check the load of every edge. The largest fixture has 1,176 vertices, degree 25 and exactly 288 pentagons on each of its 14,700 edges. All 84 vertices selected by the inverse-coset rule there are pairwise nonadjacent. The tests in the two smaller quadratic extensions find independent sets of sizes 6 and 18. For q=7 the graph has no pentagon; the edge-load asymptotic is only for large q.
