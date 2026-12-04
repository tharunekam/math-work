# Distances in bounded-degree Laurent polynomial images of real multiplicative groups

Fix the dimension q≥1, a bound D for the absolute values of all coordinate exponents of Laurent monomials, and an upper bound r for torsion-free multiplicative rank. There is a constant c(q,D,r)>0 such that for any multiplicative subgroup Γ⊂ℝ* of rank ≤r, any real Laurent-polynomial map F:(ℝ*)^q→ℝ² with the given exponent bound, and any finite B⊂F(Γ^q) of size m≥2, the number J of distinct positive distances realized in B satisfies

    J ≥ c(q,D,r) m^(1+1/(2^q−1)).

The coefficients, the group and its generators may vary. Consequently if an arbitrary n-point planar set A contains at least αn sites of this type for fixed α>0 and fixed parameters, then A has Ω(n^(1+1/(2^q−1))) rare distances. At most n/2 distances in A can be frequent. A t-term complex linear combination of real units belongs to such a set with q=t by taking real and imaginary parts of its coefficients.

## Uniform cover by lower-dimensional charts

Write X^a=∏X_i^(a_i). Let P(X) be any nonzero Laurent polynomial with the exponent bound, after combining equal monomials and dropping zeros. For each root X∈Γ^q, choose an inclusion-minimal vanishing subsum among its evaluated nonzero monomial terms. A single term cannot vanish. Divide the relation by one chosen term. The resulting equation is a nondegenerate inhomogeneous unit equation with at most (2D+1)^q−1 variable terms and constant 1. By Evertse–Schlickewei–Schmidt, the tuple of monomial ratios takes only O_{q,D,r}(1) values independently of all coefficients. Indeed the ratios belong to a Cartesian power of Γ of uniformly bounded rank. In particular one ratio X^a with a nonzero exponent vector is fixed by that tuple. There are boundedly many choices of block and dividing term. Thus all roots are covered by boundedly many nontrivial monomial equations X^a=c, whose exponent vectors are uniformly bounded.

For such a, let g be the greatest common divisor of its coordinates. An integer change of basis in GL_q(ℤ) sends the primitive exponent vector a/g to a coordinate vector. The corresponding invertible monomial change of variables maps Γ^q bijectively onto itself and turns the constraint into T₁^g=c (choose the sign of the coordinate as needed). There are at most g real unit solutions for T₁. Once T₁ is fixed, composition with F gives a Laurent-polynomial map on Γ^(q−1), called a chart here. Its exponents have a bound depending only on q and the old exponent bound, since only finitely many integer vectors a can occur and a single basis change can be fixed in advance for each. Coefficients may change freely. For q=1, the chart consists of one point.

## Each circle has boundedly many sites

For fixed q,D,r there is a uniform bound C on the number of sites of F(Γ^q) on any positive-radius circle. Prove this by induction on q, starting with q=0, a singleton. Given a circle of center x and radius d, form the Laurent polynomial |F(X)−x|²−d² over ℝ. If it is nonzero, the chart cover and induction give the asserted bound. If it vanishes identically, both real coordinate functions of F are bounded on the positive real torus. A bounded real Laurent polynomial on that torus must be constant: substitute X_i=t^(v_i), with an integer vector v separating the finitely many exponent vectors from one another and all nonzero ones from zero. The resulting Laurent polynomial in t>0 is unbounded at 0 or infinity if any nonconstant term remains. So F is constant as a Laurent-polynomial map. The bound also holds for radius zero by injectivity of the ambient sites.

In particular every pin x∈B has ≥(m−1)/C distinct positive distances to B. There are ≥(m−1)/C distinct positive radii about any given origin represented in B.

## Comparing pinned spectra

Let F₀ denote the vector of constant coefficients of F. For x,y∈B of different distances to F₀, consider the Laurent polynomial in two independent tuples U,V given by

    |F(U)−x|²−|F(V)−y|².

Its constant coefficient is |x−F₀|²−|y−F₀|²≠0. This formula holds for Laurent polynomials as the constant contributions of |F(U)|² and |F(V)|² cancel. Every other monomial involves only U or only V. At any zero, take an inclusion-minimal vanishing block that contains the constant term. Dividing by the constant gives a nondegenerate inhomogeneous unit equation. Thus the monomial values in this block range over uniformly boundedly many tuples. At least one nonconstant monomial occurs, so at least one of U,V belongs to one of uniformly boundedly many charts of dimension q−1.

Let M≥1 upper-bound the number of B sites on each such chart image, uniformly over pins. For every common pinned length, a witnessing pair contains a site in one of those images. Each fixed site and its designated pin give at most one length. Hence the spectra at x and y overlap in at most C′M lengths. All chart exponent bounds, as well as C′, depend on q,D,r alone.

For m large, take k distinct-radius pins, possible up to (m−1)/C. Summing their pinned counts and subtracting pairwise intersections gives

    J ≥ k(m−1)/C − binom(k,2) C′M.

When m/M is larger than a suitable constant, take k the integer part of εm/M, with ε>0 sufficiently small in terms of C,C′. This gives J≥c₁ m²/M. If m/M is at most that constant, the single-pin bound J≥(m−1)/C already gives J≥c₂ m²/M. Decreasing the constant includes bounded m≥2.

## The exponent

For q=1 all the chart images are singletons, so M=1 works and J≳m². For q>1 suppose the theorem holds for q−1 with exponent β=1+1/(2^(q−1)−1). A chart of the bounded enlarged exponent size contains at most C″J^(1/β) sites of B since the distances of its sites are counted by J. This includes one-site charts as J≥1. Use M=max(1,C″J^(1/β)) to obtain J^(1+1/β)≳m². The resulting exponent 2β/(1+β)=1+1/(2^q−1) proves the assertion.

The sole number-theoretic input is J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, Linear equations in variables which lie in a multiplicative group, Ann. Math. (2002), Theorem 1.1, https://doi.org/10.2307/3062133 . This is a conventional argument for the stated structured class.
