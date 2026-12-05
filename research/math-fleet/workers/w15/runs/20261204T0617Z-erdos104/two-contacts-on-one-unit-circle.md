# Two contacts on a fixed unit circle, with an arbitrary third site

Let A be any s sites on a fixed planar unit circle S, and let B be any n other sites off S. For every ε>0 the number of distinct unit circles through two distinct members of A and at least one member of B is at most

    O_ε(s n^{7/8+ε} + s^{7/6} n^{2/3} + s^{3/2} + n√s).

The proof bounds even the number of ordered triples (x,u,z) witnessing such circles. When s,n≤N this gives O_ε(N^{15/8+ε}). In a set with arbitrary additional sites on S, the only unit circle through three of those sites is S itself, costing one more circle. No assumption on the arithmetic or locus of the off-circle sites is required. The case of exactly one contact on S is a separate problem.

Translate and rotate coordinates so S is the complex unit circle. Two distinct points x,u on S can belong to at most one other unit circle, the circle centered at x+u, by reflection of the center 0 through the midpoint of the chord. If x,u are antipodal this second center is again 0 and no off-circle third point occurs. Thus the relation to count is |x+u−z|=1, for x,u∈A and z∈B. We may keep the diagonal x=u, since this only enlarges the count. If z=0, then u/x is a primitive cubic root of unity, so this pin contributes at most 2s triples. Put it aside. All remaining z satisfy z≠0 and |z|≠1.

## The complex correspondence and its branch value

Use previously fixed complex conjugates of the parameters as coefficients. On the variables x,u in C××C× replace conjugation of unit-circle parameters by reciprocation. Set w=z−x and W=bar(z)−1/x. The equation takes the form

    (u−w)(u⁻¹−W)=1,     u²−wu+w/W=0.

The second form holds whenever W≠0; W never vanishes for real unit-circle x and our allowed z. Clearing denominators gives the polynomial

    F_z(x,u)=(bar(z)x−1)u²−(z−x)(bar(z)x−1)u+x(z−x).

It has degree at most 2 in either variable. There is no vertical component: a common root of all three coefficients in u would have x=1/bar(z) and x(z−x)=0, impossible for z≠0 and |z|≠1. The monic quadratic discriminant over C(x) is

    (w/W)(wW−4).

At x=z the factor w has a simple zero, W is finite and nonzero, and wW−4=−4. The discriminant has odd valuation there, proving irreducibility over C(x) and ramification over x=z of the degree-two map to the x-line. The same argument gives a branch value at x=1/bar(z), although only x=z is needed. Symmetry in x and u follows from their original equation. The closure C_z in P¹×P¹ is therefore irreducible and its two projections on its smooth projective normalization are finite of degree two. The odd-valuation criterion follows locally by completing the square in characteristic zero: adjoining the square root of a rational function of odd order has ramification index two.

## Components for ordered pairs of pins

For each pair z,z′ of distinct allowed pins use the two relations F_z(x,u)=F_z′(y,u)=0. On smooth projective normalizations take their fiber product over the common u-line. Each of its irreducible components dominates both curves. Indeed the two maps are finite and flat over the nonsingular u-line, and the fiber product has no vertical components: over a small affine base its coordinate algebra is finite free over the base, its generic fiber is separable reduced, and localization into the generic fiber is injective. Each component is finite onto the u-line and consequently dominates each of the two original irreducible curves. Every actual triple satisfying both equations lifts to the normalized fiber product, by choosing either lift of each curve point above that value of u.

On each component, projection onto (x,y) is birational to its image. The two monic quadratics in u are over C(x,y). If they differ then their common root is rational over this field by subtracting the equations. If identical, comparison gives z−x=z′−y and bar(z)−1/x=bar(z′)−1/y (the common first difference is nonzero as a function). Then y=x+z′−z and 1/x−1/y=bar(z)−bar(z′). Both constant differences are nonzero, forcing x to satisfy a fixed quadratic, contrary to dominance. Thus the two function fields coincide.

The (x,y)-image Γ lies on the nonzero resultant in u of the two cleared quadratics. The resultant has bidegree at most (4,4). It is nonzero because the fiber product just constructed is finite over a curve and has dimension one; over generic (x,y) all leading coefficients are nonzero, a common root would produce a two-dimensional component if the resultant vanished identically. Equivalently, for generic fixed x there are at most two u and for each at most two y. Consequently Γ has bidegree at most (4,4). There are only boundedly many image components per pair of pins. Use the actual dominating images, without adding potential extraneous resultant factors at exceptional denominator values.

In the tower of function fields C(x)⊂C(C_z)⊂C(Γ), ramification indices multiply. Every place of C(C_z) has an extension to C(Γ). The projection of Γ to x therefore has branch value x=z. Likewise its projection to y has branch value y=z′. Thus a fixed Γ comes from boundedly many ordered pairs of pins. Explicitly, if its irreducible affine equation is f(x,y), all its finite branch values in x occur among the zeros of the leading y-coefficient times Res_y(f,∂_y f). This product is nonzero in characteristic zero; away from its zeros the fibers are simple and the projection is unramified. For bidegree at most (4,4) the product has degree at most 32 in x. The same bound holds in y, so at most 32² ordered pairs give that image, independently of the point sets.

## Real incidences and the dimension of the family

Choose common rotated coordinates so the omitted point of one rational Cayley chart is not in A. In each endpoint coordinate use x=(1+iX)/(1−iX), with real X, and likewise for y. These projective linear substitutions preserve the bidegrees of image equations. Clearing the projective factors gives plane curves of degree at most 8. The changes are invertible rational maps, preserving the component multiplicity bound. For a component in these coordinates which differs from its complex conjugate, every real point is in the intersection with its conjugate. Bézout bounds these real points by 64. Charging them once per pin pair costs O(n²) altogether. For a component fixed by conjugation, its irreducible polynomial has a real representative up to scalar. Components with only finitely many real points can also be charged at O(1) per component: any nonsingular real point has a real arc by the implicit function theorem, and singularities are bounded by Bézout with a nonzero first derivative. Retain the real curves with arcs, identifying coincident components. No two distinct retained curves share an irreducible component, and each stands for at most 32² pin pairs.

Their coefficient points in the projective space of equations of degree at most 8 lie in a fixed algebraic family of dimension at most four and bounded complexity. Here are details accounting for factors. Allow the four parameter coordinates z,bar(z),z′,bar(z′) to vary independently over C in the numerator resultant followed by the Cayley substitutions. Its projective coefficient map is algebraic on the open set where the resultant is nonzero, and contains all allowed parameter pairs. Homogenize to total degree 8 in the two endpoint coordinates and one extra coordinate. For each fixed 1≤e≤8, impose the projective polynomial identity [F G]=[R] with R such a resultant, F homogeneous of degree e, G homogeneous of degree 8−e. For a fixed nonzero R there are only finitely many projective choices, by unique factorization, including multiplicities of irreducible factors. Thus the incidence space of parameters and projective factors has dimension at most four by the fiber dimension theorem. Its projection to [F] has closure of dimension at most four. All maps, degrees and ambient dimensions in this construction are fixed, so the coefficient varieties have bounded degree independent of A,B. Taking their union with their conjugates gives varieties defined over R of the same dimension; their real coefficient loci contain all retained curves. This proves the required bound on the family, including possible special pin pairs where the resultant factors. For references to the underlying geometric results see the Stacks Project, [Dimension of fibres](https://stacks.math.columbia.edu/tag/05F6), and Bézout's theorem for complex plane curves, for instance Proposition 4.3 in [Zahl](https://arxiv.org/abs/1203.4600).

For m points and N curves from a four-dimensional bounded-complexity real algebraic family with no shared components, Sharir and Zahl give

    I = O_ε(m^{1/2} N^{7/8+ε} + m^{2/3}N^{2/3} + m + N).

If a component family has dimension less than four, it may instead be put in a four-dimensional projective family of bounded degree by taking a cone repeatedly with general vertices. This allows application of the stated s=4 theorem uniformly. The source is [M. Sharir and J. Zahl, Cutting algebraic curves into pseudo-segments and applications, Theorem 1.3](https://arxiv.org/abs/1604.07877).

## Recovering the number of triples

Let T count the ordered triples for the retained pins. For u∈A, let d(u) count the pairs (x,z) giving such a triple. Thus Σ_u d(u)=T. Pairing ordered triples at each u produces Σ d(u)²≥T²/s walks with endpoints x,y. For fixed u,z there are at most two possible x because w and W are nonzero on actual sites and the correspondence is quadratic. Therefore walks whose two pins coincide number at most 2T. For distinct pins, each quadruple (x,y,z,z′) supports at most two actual intermediate u, again by the quadratic. We count their possible quadruples by incidences of A×A in the Cayley chart with the endpoint curves. The discarded finite real loci and uniformly bounded curve multiplicities above give

    T²/s ≤ 2T + O(I + n²),     m≤s², N=O(n²).

Solving this inequality, substituting the incidence bound and absorbing the center pin gives

    T_total = O_ε(s n^{7/8+ε} + s^{7/6} n^{2/3} + s^{3/2} + n√s).

The edge-to-circle reduction counts each actual circle at least once as soon as it has two distinct A-contacts and an off-support contact. The earlier LeftToSolve Erdős 104 note #996059 described the 15/8+ε target as informal for general algebraic supports. Note #1000538 reported a 35/18 estimate for that broader two-support setting conditional on a preprint and its extraction theorem. The argument here uses the common support's exact unit radius and handles arbitrary off-support sites directly.
