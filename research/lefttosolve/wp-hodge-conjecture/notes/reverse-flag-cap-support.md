# R2.H1: support realization by reverse-flag simplicial cap product

Paper proof, no native verdict. This simplifies the finite dual-cell alternative in chern-trivialization-support.md. It proves the image inclusion needed for divisor realization without constructing a support-duality isomorphism or PL manifold dual blocks.

## Ordered-complex lemma

Let K be a finite simplicial complex, A a subcomplex, K' the barycentric subdivision and A' the subdivision of A. Its vertices are nonempty simplices of K; a simplex is a chain under inclusion. Order the vertices globally by decreasing simplex dimension, breaking ties arbitrarily. Each simplex of K' is then a descending flag [sigma_0,...,sigma_t]. Because A is closed under taking faces, the vertices belonging to A form a terminal segment of each flag. Let C be the full subcomplex on vertices corresponding to simplices outside A. Its realization is contained in |K| minus |A|: in the common barycentric subdivision a point in both subcomplexes would have a nonempty support of vertices in both, impossible.

Fix a field Q (the argument works over any commutative coefficient ring), an n-cycle z in simplicial chains of K', and a degree q cohomology class alpha, with 0 <= q <= n. Assume the restriction of alpha to C is zero. Choose a cocycle a representing alpha. For q>0, choose a (q-1)-cochain b on C with delta b = a|C. Extend b by zero on the other ordered simplices of K', and replace a by a - delta(extended b). The resulting cocycle a' represents alpha and vanishes on every q-simplex of C. For q=0 the restriction of a itself must be zero (there are no degree -1 cochains in ordinary cohomology), so simply use a'=a.

Use the Alexander-Whitney cap convention evaluating on the initial face and returning the terminal face. On an ordered n-simplex, the formula is
    a' cap [sigma_0,...,sigma_n] =
      a'([sigma_0,...,sigma_q]) [sigma_q,...,sigma_n].
Any degree-dependent sign from a different cap convention is irrelevant to the support statement. If the coefficient is nonzero, the initial face cannot be in C, so some sigma_i for i<=q belongs to A. Every later sigma_j is a face of sigma_i; hence sigma_q,...,sigma_n all belong to A. Therefore a' cap z is literally a chain in A', not merely homologous to one. The cap boundary identity for a cocycle and a cycle implies its boundary in K' is zero. Inclusion of simplicial chains is injective, so the restricted chain is a cycle in A'. Its inclusion has homology class alpha cap [z] by the usual cap product identity on homology. This proves
    ker(H^q(K') -> H^q(C)) cap [z]
      subset image(H_(n-q)(A') -> H_(n-q)(K')).
No complement deformation retraction, dual-cell regularity, excision or relative Poincare-Alexander isomorphism is needed for this inclusion. The reverse ordering is essential: with increasing dimensions the terminal face need not lie in A. This is an ordinary (not reduced) chain argument, including A empty or all of K and q=n.

## Apply to H1 divisor realization

Let M be the compact oriented analytic manifold of a smooth projective resolved component of complex dimension k+1, and let D be the closed algebraic complement of a nonempty Zariski open trivializing the algebraic line bundle. Use a finite compatible triangulation of the pair (M,D(C)), merely a topological triangulation, not necessarily a PL manifold triangulation. Let alpha be the rational degree-two Chern class divided by the nonzero clearing denominator. By restriction naturality and trivialization alpha restricts to zero on M minus D(C), hence also to |C|. Transport alpha to simplicial cohomology, take the simplicial fundamental cycle z of M, and apply the lemma at n=2k+2, q=2. Ordinary cap-product Poincare duality and its simplicial/singular comparison identify the resulting homology class with PD_M(alpha). The chain produced lies in D(C). Its proper pushforward therefore factors through the actual algebraic image of D; the earlier analytic-derivative-cover note supplies a separate route for the registered hyperplane support criterion. This avoids formalizing full supported duality, which is stronger than the desired image inclusion.

## Formalization boundary

The finite combinatorial part reduces to a total order on flags, cochain restriction/zero extension, the explicit cap formula and the cap boundary identity. For registered singular chains, use the ordered affine simplices of the triangulation composed with its homeomorphism to M; compatibility with singular cup/cap and fundamental classes remains to be checked. Still required: compatible finite triangulation of the actual pair, singular Chern restriction and period comparison, ordinary PD, rational polarized lifting from singular support, proper-image algebraicity and the exact registered chain transport. This is a paper-level simplification only; no theorem has been kernel checked and no active verification input is changed.
