# Nearly n rare distances on arbitrary subsets of polynomial-size affine lattice boards

Let P be n≥2 distinct planar points. For a realized length d, let L(d) be the number of nonzero displacement vectors of length d realized by P up to the identification v∼−v. Put L=max_d L(d). Let m be the maximum number of sites at any one positive distance from any one site of P, so m≤2L. Then the number R(P) of realized distances on at most n unordered pairs satisfies

    R(P) ≥ floor((n−1)/(mL)) ≥ floor((n−1)/(2L²)).

This bound implies R(P)≥n^(1−o(1)) for arbitrary n-point subsets of invertible affine images of integer boards of area MN≤n^C for any fixed C, uniformly in the subset, real affine transformation and board dimensions. The subset may have vanishing density. In particular the conclusion applies to arbitrary sets of n integer points with all coordinates of polynomial magnitude.

## Diameter peeling

A particular unsigned diameter displacement occurs on at most one unordered pair in every subset Q of P. In fact, orient the vector as h. If x,x+h,y,y+h lie in Q of diameter D=|h|, then

    |x−y|²+|h|² = (|x−y+h|²+|x−y−h|²)/2 ≤ D²,

forcing x=y. Thus Q has at most L diameter pairs. Select one endpoint of each diameter pair and delete the resulting cover of at most L vertices. If two or more sites remain, their diameter strictly decreases.

Perform k=floor((n−1)/(mL)) steps. If k=0 the stated inequality is immediate. Before each of the k steps at most (k−1)L≤(n−1)/m−L≤n−2 sites have been deleted, so a diameter exists. For each chosen diameter all original pairs at that length meet the cumulative set of at most kL deleted sites. A pair surviving its own step would have been in that step's diameter graph, whose edges were all covered. At every deleted site at most m incident edges can have this length, so its original multiplicity is at most kLm≤n−1. The k successive diameters are distinct. This proves the bound.

## Uniform lattice displacement lemma

Let S=MN, and represent displacements using integer coordinates with absolute values ≤S. Their physical squared length is a positive definite real binary quadratic form Q₀(x,y). Any prescribed positive squared length has at most S^o(1) unsigned displacements, uniformly in Q₀. Here S^o(1) means there is an absolute function of S growing more slowly than S^ε for every fixed ε>0.

If at most two unsigned vectors have the given length the claim is immediate. Otherwise choose three. Their rank-one matrices vvᵀ are affinely independent: along a line one of three distinct matrices would be a strict convex combination of the other two, which has rank two since distinct unsigned parallel vectors cannot have equal nonzero length. Thus the corresponding triples (x²,xy,y²) give two linearly independent integer differences with coordinates O(S²). Their cross product yields a nonzero integer vector with coordinates O(S⁴), parallel to the coefficient triple of Q₀. By a choice of sign we get, after rescaling, an integral positive definite form Q=Ax²+Bxy+Cy² with coefficients O(S⁴). Its common value q at the chosen length is a positive integer O(S⁶).

Let Δ=B²−4AC<0. In the imaginary quadratic field ℚ(√Δ), the map (x,y)↦(2Ax+By)+y√Δ is injective, takes algebraic integer values, and has norm 4Aq=O(S¹⁰). For any imaginary quadratic field, at most 6τ(j) algebraic integers have specified positive norm j. Indeed each principal ideal has at most six generators since there are at most six units. For a prime power p^e there are at most e+1 ideals of that norm by prime splitting, ramification or inertia. Unique factorization of ideals and multiplication over primes give at most τ(j) ideals of norm j. The standard elementary divisor bound thus gives at most S^o(1) possible vectors. All implied estimates are uniform over the field, the form, and the chosen length.

When S≤n^C this bounds both L and m by n^o(1). Diameter peeling gives R(P)≥n^(1−o(1)) as asserted. This is an ordinary mathematical proof for a restricted class, and makes no assertion about priority or the unrestricted formal theorem.
