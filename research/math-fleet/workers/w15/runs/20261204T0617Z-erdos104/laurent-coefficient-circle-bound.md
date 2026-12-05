# Sharp circle count for Laurent polynomial point sets with independent angular variables

Let K⊂C be a field closed under complex conjugation. Let t_1,...,t_m be unit complex numbers algebraically independent over K. Take any coefficient set D⊂K containing zero. A site may be the value at t of any Laurent polynomial over K with coefficients in D. There are no bounds on m, exponents, number of terms, heights or coefficient sizes, apart from the explicit assumptions on D and algebraic independence.

Write U_D(s) for the maximum number of unit circles containing at least three of s distinct sites in D, regarded as a subset of the plane. Let P be n distinct Laurent polynomial sites. For an exponent j and a fiber F obtained by holding all coefficients except the jth fixed, let s_F be its number of sites. Then

    U(P) ≤ 4 n^(3/2) + Σ_(j,F:s_F≥3) U_D(s_F).

In particular, if U_D(s)=o(s²) uniformly, then U(P)=o(n²) uniformly. If U_D(s)=O(s^α) for some α>1, then U(P)=O(n^(3/2)+n^α). When D is contained in a line the first term suffices. For D equal to the Gaussian integers, or the complex numbers whose real and imaginary parts are totally real algebraic integers, the resulting O(n^(3/2)) is sharp in order. The base estimate for the latter D follows from cyclotomic-thinning-and-integral-rectangles.md. Lower examples already use only zero and one as coefficients.

## Radial differences in the Laurent ring

Use variables X_1,...,X_m. The involution * conjugates coefficients and sends X_j to X_j⁻¹, agreeing at the given evaluation with physical complex conjugation. For any rich circle choose three different sites on it. Its center c is a rational function in the variables over K: the two perpendicular-bisector equations in c,c* have a nonzero determinant, because the three input sites are noncollinear. Evaluation at t is injective on the rational function field. Thus for every site p_i on this circle, f_i=c−p_i satisfies the formal identity f_i f_i*=1. Distinct geometrical centers have distinct rational representatives, and all formal identities over K persist after extension of constants.

Consider the Laurent unique factorization ring over the algebraic closure of K inside C; it is stable under conjugation. At any irreducible Laurent prime h, all poles of the f_i have the same order since their differences are Laurent polynomials. The identities f_i f_i*=1 pair zeros with poles under *. Thus the finite-prime divisors of all f_i coincide. The quotient f_i/f_j is a Laurent unit d X^v with |d|=1. If h were a pole, then h would divide dX^v−1 for every pair, since (dX^v−1)f_j is Laurent. Choose two distinct contacts. If v=0 the nonzero constant d−1 cannot be divisible by h (and d=1 would identify the contacts). If v≠0, write v=k v_0 with v_0 a primitive integer vector and k>0. Every irreducible factor of dX^v−1 is associated to X^(v_0)−ξ for some |ξ|=1, by completing v_0 to an integer basis and factoring the resulting one-variable polynomial. Each such prime is fixed up to a Laurent unit by *. Its valuation in f_i f_i* is twice its valuation in f_i, so it cannot be a pole. This proves f_i has no Laurent-prime pole. Since f_i*=1/f_i is also Laurent, f_i itself is a unit, a monomial β_i X^(v_i) with |β_i|=1. The center is Laurent as well.

In coefficient-vector language, a contact differs from the center in a single exponent coordinate, by a complex increment of modulus one. All needed indices occur among the finite union of the sites' supports. A center with a nonzero coefficient outside that union would force all contacts to differ only there, hence to be the same site.

## Counting different exponent coordinates

First count centers with contacts using at least two distinct exponent coordinates. For each such center choose a triple exhibiting two or three coordinates. Color the exponents independently red or blue. With probability at least one half the selected triple has two changes of one color and one change of the other. Consider two red changes and one blue change. Write coefficient vectors as pairs (x,y) of red and blue blocks. For a fixed center blue block y, let s_y count the sites with that same blue block. Two red contacts bound the number of admissible physical centers in that row by 2 binom(s_y,2), because two distinct planar points lie together on at most two unit circles. A blue contact bounds it also by n: the center's red block must then be the red projection of some input site, and a fixed pair of coefficient blocks specifies one center. Summing min(s_y²,n)≤√n s_y gives at most n^(3/2). Interchanging the colors, and compensating for the selection probability, gives the displayed factor four.

If all contacts use a single exponent j, they are in one fiber where only that coefficient varies. Subtracting the common other coefficients and dividing by t^j is a Euclidean isometry. The sites in that fiber correspond to s_F distinct members of D and contribute at most U_D(s_F). This proves the first formula.

## Summation independent of the number of variables or indices

An unordered pair of distinct sites lies in at most one single-coordinate fiber. Hence Σ_(j,F) s_F(s_F−1)≤n(n−1). Also

    Σ_(j,F) s_F log s_F ≤ n log n.

Indeed, for a uniformly chosen site with coefficient table X, the jth contribution divided by n is the conditional entropy H(X_j | all the other coordinates). Conditioning on only the preceding coordinates can only increase this entropy; summing those latter terms gives H(X)=log n by the finite chain rule. Only finitely many coordinates are involved.

If U_D(s)=o(s²), split at an arbitrary fixed large threshold B. The contribution from s≥B is at most a constant times n² sup_(s≥B) U_D(s)/s² by the pair bound. The contribution from 3≤s<B is O_B(n log n) by the entropy bound. Let n and then B tend to infinity. For a power bound with α>1, one has max_(3≤s≤n) s^(α−1)/log s=O_α(n^(α−1)/log n), by elementary monotonicity above a fixed threshold. Multiplying the entropy inequality proves the quantitative assertion.

## Exact count in the generic Elekes example

Let H be any finite simple graph. For algebraically independent unit variables t_i over the rationals, take the n=|E(H)| sites t_i+t_j, one per edge ij. Then

    U(P) = number of triangles of H + number of vertices of H with degree at least 3.

Two sites on a common rich circle have difference supported on at most two exponents by the radial-unit proof. Therefore their original two-element edge labels must intersect, since disjoint edges would give a four-term difference. Any pairwise intersecting family of at least three distinct two-element sets is either a star or consists of the three edges of a triangle. In a star the center is t_i for its common vertex i; in a triangle it is t_i+t_j+t_k. These formulas follow directly from the unit distances, and three sites specify a unique circle. The listed centers are all distinct by algebraic independence. Conversely each listed object produces the asserted rich circle.

The complete graph construction attains order n^(3/2). For the upper leading coefficient, 6 times the triangle count equals the trace of the cube of the graph's real symmetric adjacency matrix and is at most (2n)^(3/2), by its eigenvalues and the squared trace norm. The number of listed star centers is at most 2n/3. Thus within this family the leading constant √2/3 is attained along complete graphs. Elekes's original construction uses the pair-sum sites and triple-sum centers; the exact classification here assumes algebraic independence. G. Elekes, “n points in the plane can determine n^(3/2) unit circles,” Combinatorica 4 (1984), 131. https://doi.org/10.1007/BF02579212

Algebraic independence is over the entire coefficient field of the given representation. Introducing generators and then choosing coefficients that algebraically constrain those generators does not establish this hypothesis for arbitrary real sites. The unrestricted original remains open.
