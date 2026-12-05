# Fixed-radius circles on lattices with integral or generic quadratic metrics

Let P have n distinct points in a translate of a rank-two Euclidean lattice. Use a lattice basis as coordinates, so squared distances are measured by a positive-definite quadratic form. Similarities of the physical plane allow the metric and the counting radius R to be scaled together. Count distinct radius-R circles containing at least three points of P.

## Integral metrics

Suppose the chosen metric has integral Gram matrix G=[[a,b],[b,c]], with determinant Δ=ac−b²>0, and R²=A/B in lowest terms, A,B positive integers. Uniformly over G and the positions of all n sites, the number U satisfies

    U ≤ 12 n τ(4A²) max {τ(j) : 1 ≤ j ≤ 16A²}.

Here τ is the ordinary divisor-counting function. In particular for each ε>0 this is O_ε(n A^ε), and for A at most a fixed power of n it is n^(1+o(1)) as an upper bound. Neither a covolume bound nor a bounding box for the sites is needed. An irrational R² gives U=0 in an integral metric: subtracting the squared-distance equations of three contacts produces a nonsingular rational linear system for the center, so its squared radius is rational. An arbitrary rational Gram matrix can be cleared of denominators provided R² is scaled by the same multiplier.

Write Q(v)=vᵀGv. A shortest nonzero lattice vector is primitive, hence extends to a unimodular basis. Make this the first basis vector, still writing a,b,c for the resulting integral coefficients. Now a is the minimum nonzero lattice value of Q. If there is no contributing pair the claim is immediate. Otherwise a≤4R².

Take an oriented chord v from a contact of any rich circle, putting that contact at the lattice origin. For its rational center w, m=Q(v) is a positive integer, m≤4A/B, Q(w)=A/B, and 2 vᵀGw=m. The planar Gram determinant identity gives

    4mA/B − m² = 4Δ det(v,w)².

Write Δ=d e² with d positive and squarefree. Completing the square gives

    (2A−Bm)² + d (2Be det(v,w))² = 4A².

The second coordinate Y=2Be det(v,w) is rational. Since dY² is an integer and d is squarefree, Y is integral: every prime in its reduced denominator would have to divide d to at least its second power. Thus each candidate m gives an integral representation of 4A² by X²+dY². Distinct m give distinct first coordinates.

For every positive L and squarefree positive d, there are at most 6τ(L) integral representations X²+dY²=L. Indeed X+Y√(−d) is an algebraic integer in the maximal order of the imaginary quadratic field. Its principal ideal has norm L, and each such ideal has at most six generators of this norm because the unit group has order at most six. A rational prime power p^k allows at most k+1 distributions among primes above p: in the split case the two exponents sum to k, in the inert case there is at most one choice, and in the ramified case again one. Unique factorization of ideals gives at most τ(L) ideals of norm L. No unique factorization of elements is used.

There are consequently at most 6τ(4A²) candidate m. For each, the lattice-displacement identity

    a m = (a v₁+b v₂)² + d(e v₂)²

injects the allowed v into the representations of a m, so at most 6τ(a m) displacements occur. Minimality of a gives a m≤m²≤16A². Each pin has at most as many possible neighboring contacts as there are nonzero displacement vectors. Each contributing circle has at least three pairs, while any unordered pair supports at most two equal-radius circles. Counting oriented pairs gives 3U≤n·(number of possible displacement vectors), proving the estimate.

For the common square mesh Q₀⁻¹ Z² and physical radius 1, take the Euclidean lattice metric on Z² and R=Q₀, hence A=Q₀². The statement applies uniformly to any sparse subset even if its diameter is arbitrarily large. This is an estimate for a common mesh. Related prior work by @Mpouralntinio, public research note 1015405 (2026-12-02), treats individually varying local denominators in totally real fields. Its arithmetic hypotheses and reported exponent differ. See the branch's site-prior-work.json and https://www.lefttosolve.com/p/Erdos104.erdos_104 .

## Generic metric shapes

Suppose the two normalized shape parameters b/a,c/a lie on no nonzero polynomial over Q of total degree at most three. Then for **every** R>0 the number of rich radius-R circles is at most 2n. The same uniform conclusion holds for homothetic copies of this lattice, even with the mesh chosen after R. The hypothesis holds outside a countable union of algebraic curves in the positive-definite shape space. It allows algebraic examples: take a=1, b=t, c=t⁴ for a positive real algebraic t>1 of degree at least 13. The ten monomials of total degree at most three then give distinct powers of t of degree at most 12.

For a noncollinear lattice triangle based at a vertex with sides u,v, the standard circumradius formula is

    4R² det(G) det(u,v)² = Q(u)Q(v)Q(v−u).

For two triangles with equal R, cross-multiply their integer squared determinants. This gives a homogeneous equality of cubic products evaluated at (a,b,c). By the shape hypothesis it is an identity in Q[X,Y,Z]: after setting X=1 the polynomial vanishes identically, and dehomogenization is injective on homogeneous cubics of this fixed degree. For each nonzero integer h=(r,s), the linear factor r²X+2rsY+s²Z is irreducible. Two such factors are associates precisely when their two input vectors have the same projective direction, by the rank-one matrices h hᵀ. Unique factorization therefore forces the multisets of side directions to agree between the two triangles.

Relabel their vertices by the direction of the opposite side. The first two corresponding side vectors of the second triangle are λu and μv. Its third side is parallel to v−u, which, by independence of u and v, implies λ=μ. Thus the triangles differ by a homothety and a translation. Equal positive circumradii force the homothety ratio to be +1 or −1. For any fixed R admitting a rich circle choose a reference triangle and distinguish one vertex of it. Every rich circle contains a translated reference triangle or its negative; its center is accordingly one of the n occupied vertex positions plus or minus the single reference center offset. There are at most 2n such centers.

Both results are global in the given classes and use exact triple incidences. They do not supply a low-numerator integral model or a generic lattice shape for arbitrary P. For the divisor bound see Terence Tao, “254A, Notes 1: Elementary multiplicative number theory,” Lemma 30, https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/ .

## Sharpness for the generic bound

Already linear independence over Q of the three Gram entries forbids four distinct concyclic lattice sites. Translate one site to zero and use two other sites as a rational basis. The transformed three metric coefficients A,B,C remain linearly independent: this invertible rational change of basis acts invertibly on the three-dimensional space of symmetric forms. Write the fourth point as (s,t) in the resulting coordinates. Its circle equation, after subtracting the equations at (0,0),(1,0),(0,1), is A(s²−s)+2Bst+C(t²−t)=0. Rational independence gives s,t in {0,1} and st=0, repeating a site. For the stronger cubic-independent shapes, take the M-by-M array of lattice sites. The two triangular halves in each of its (M−1)² elementary cells are translates or point reflections of one reference triangle. They therefore give 2(M−1)² distinct circles of one radius, since coincident circles for distinct triangles would contain four lattice sites. The constant 2 in the generic bound is asymptotically sharp.

## Generic planar projections of arbitrary algebraic rank

Let L map Z^r linearly into the real plane with planar generators (x_i,y_i), r≥2. Assume that their 2r coordinates satisfy no nonzero rational homogeneous polynomial of degree ten. This holds off a countable union of proper algebraic sets, and does not impose a bound on integer coefficients in the group. For every n-element subset of any translate of L(Z^r), and simultaneously for all radii, the same upper bound 2n holds.

For an abstract integer edge e let q_e=|Le|², a homogeneous quadratic in the coordinates of L. For an independent pair u,v of integer edges, write D_(u,v)=det(Lu,Lv). This is a nonzero quadratic: a rational change of variables in the two r-coordinate rows of L gives u=e₁, v=e₂ up to nonzero constants. The degree-ten genericity excludes zeros of these quadratics and ensures injectivity on integer points as well (a lower-degree homogeneous relation could be multiplied by a nonzero formal monomial to degree ten).

The circumradius formula implies that two equal-radius triangles yield an identity of the shape

    (∏_{e∈T} q_e) D_(u',v')² = (∏_{e'∈T'} q_e') D_(u,v)².

Here T denotes the three difference vectors u,v,v−u. Complexify the independent variables by z_i=x_i+i y_i and w_i=x_i−i y_i. Then q_e=(e·z)(e·w) splits into nonzero linear factors. By contrast, the determinant quadratic for any independent pair is irreducible over C: after an invertible rational change of index basis it is a nonzero scalar times x₁y₂−x₂y₁. This last polynomial is primitive and linear in x₁ with relatively prime coefficients y₂ and −x₂y₁. Unique factorization therefore matches the linear factors e·z with the corresponding factors of the other triangle; none can match a w-only linear factor or a determinant factor. Proportional linear forms give proportional abstract edge vectors over Q. Alignment and the common-scale argument above apply in the abstract rational span of u,v and again give translations of ±T. At most two choices per pinned site yield the claimed bound. This includes freely independent sequences with infinitely many generators if the condition holds on every finite subfamily.

Four distinct sites of such a projected group cannot be concyclic. If they were, every three would give a triangle of the same radius, and all six intersite segments would have at most the same three directions. In the convex quadrilateral given by four points on the circle, the diagonals have two distinct directions and neither diagonal is parallel to any side, since it shares a vertex with every side; there are at least two different side directions. This contradiction also verifies sharpness of the 2n bound on large square boxes in the group generated by any two independent elements.
