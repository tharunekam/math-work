# Low-degree obstruction for binary direction-template Ramsey certificates

Independent support scope for W163; parent claim remains generation 2, w163-erdos161-triple-constraints. Base 407334c1dc29d15a9ddfc70c71f280afc2de6836. This is not a solution of the $500 root and is not for submission. The foreground one-coordinate graph-lift and signed-orientation bijection are separate.

## The diagonal constant-subspace lemma

Let V=F₂^m and let P:V×V→F₂ have Boolean algebraic degree at most D. Suppose P(a,b) for independent a,b is the line sign s(span(a,b)) of W163's affine template. For D≥1 put

B_D(t) = Σ_{j=0}^{D−1} (D−j) binom(2t,j).

**Claim.** If m−t > B_D(t), every t-dimensional U on which P is constant equal to P(0,0) can be enlarged by one dimension after first using the cyclic symmetrization described below. In particular, if m−(r−1)>B_D(r−1), there is an r-dimensional subspace on which the symmetrized P is constant; all triples of that subspace have the same original direction sign. For arbitrary P not arising from a direction template, the analogous lemma has 3B_D(t) on the right.

Proof: Replace P by P*(a,b)=P(a,b)+P(b,a+b)+P(a+b,a). This does not increase degree, agrees with P on independent pairs, has P*(0,0)=P(0,0), and is invariant under the order-three linear map (a,b)↦(b,a+b). The restriction asserted for U is for P*, not necessarily the originally chosen extension on dependent pairs. Subtract its value at the origin, obtaining Q. Start with U=0, where Q vanishes.

Fix a basis u₁,…,u_t of U and a complementary subspace C of dimension m−t. Put A=Σα_i u_i and B=Σβ_i u_i. For x∈C, expand the Boolean function Q(A+x,B) in its unique multilinear polynomial in the 2t scalar variables α,β. The coefficient of the monomial indexed by J is a polynomial p_J(x) of degree ≤D−|J|: each substitution into a monomial uses linear forms in the scalar variables and the coordinates of x, and multilinear reduction cannot increase degree. At x=0 every coefficient is zero by the inductive hypothesis. Coefficients with |J|>D vanish, and coefficients with |J|=D are constant in x and therefore identically zero. Only the coefficients with |J|<D remain, and their total degree is at most B_D(t).

If the number of free x coordinates exceeds this total degree, there is a nonzero common zero. Indeed the indicator of a common zero is the Boolean polynomial ∏_J(1+p_J(x)); its degree is less than m−t, so every monomial omits at least one coordinate, and its sum over the binary cube is zero in F₂ by pairing that coordinate. Hence the number of common zeros is even, and zero is already a solution. Take a nonzero one; it lies outside U. Then Q(A+x,B)=0 for all A,B∈U. By cyclic invariance this also gives Q(A,B+x)=0 and Q(A+x,B+x)=0 (the linear map permutes the three nonzero coordinate-offset pairs, and its action on U×U is invertible). Along with Q(A,B)=0 this exhausts the pairs in (U+⟨x⟩)². This proves the extension and induction. Without the cyclic symmetry one imposes all three offset cases independently, yielding 3B_D(t). Degree zero is immediate.

This is an adaptation of the finite-field low-degree constant-subspace / affine-disperser obstruction, not a claim of priority for that method. See Gil Cohen and Avishay Tal, *Two Structural Results for Low Degree Polynomials and Applications*, https://arxiv.org/abs/1404.0654 (2014; APPROX/RANDOM 2015), and the classical Chevalley–Warning parity argument. The diagonal pair restriction, explicit coefficient budget, and Ramsey-template consequences above are the present support derivation. W163's previous affine syndrome/rank audit d646679d and W60's conditional classification e7459405 are credited.

## Consequences for the actual W163 construction

For any fixed D≥2 the bound gives r=Ω_D(m^(1/(D−1))), since B_D(t)≤D²(2t)^(D−1) for t≥1. The affine subspace of size 2^r has constant triple signs and all tetrahedron parities zero. In particular, no bounded-degree sequence of line-sign templates can certify that every k-set meets an odd tetrahedron with m/k²→∞. This conclusion concerns the all-switchings parity-coverage certificate; it does not rule out a particular switching merely because the parity certificate fails.

The obstruction persists even for degree growing logarithmically. Let r=ceil((log₂ m)/2) and suppose D≤(log₂ m)/3. For 0≤t<r, using z=1/4,

B_D(t) ≤ D·4^(D−1)·(5/4)^(2t)
        ≤ D·m^(2/3+log₂(5/4)).

The exponent is strictly below one (approximately 0.988595). Thus for sufficiently large m the extension condition holds through r, and the compatible set has at least √m vertices. This gives a necessary asymptotic degree threshold for this parity-certificate approach: a template family witnessing m/k²→∞ must eventually avoid having degree ≤(log₂m)/3. The threshold is for a polynomial extension in the two binary difference vectors, not for an arbitrary encoding of the projective lines.

### Entropy refinement

The constant 1/3 above is not optimal. Fix any δ<1/2, take D≤δ log₂m and r=ceil((log₂m)/2). Set z=δ/(1−δ)∈(0,1). For t<r,

B_D(t) ≤ D z^(−(D−1))(1+z)^(2t) ≤ D m^H₂(δ),

where H₂(δ)=−δ log₂δ−(1−δ)log₂(1−δ)<1. The last inequality uses 2t≤log₂m and D−1≤δ log₂m. Thus the same extension succeeds to r for all sufficiently large m. More generally, for any fixed λ≥1/2 and D≤δ(2λ log₂m), taking r=ceil(λ log₂m) works if 2λ H₂(δ)<1, yielding a compatible set of size at least m^λ.

A quantitative near-half threshold follows by taking L=log₂m and δ=1/2−sqrt(ln(L)/L) for sufficiently large L. Binary entropy satisfies 1−H₂(1/2−ε)≥2ε²/ln 2 by integrating its second derivative H₂''(x)=−1/[ln 2·x(1−x)]≤−4/ln 2. Consequently m^H₂(δ)≤m/L² and B_D(t)≤m/(2L) when D≤L/2−sqrt(L ln L). This too gives the r-dimensional constant subspace. Hence a superquadratic parity-coverage sequence must have degree greater than L/2−sqrt(L ln L) eventually. This sharper threshold is still a necessary condition only, not a construction.

A stronger conclusion for D≤3 survives **arbitrary edge switching**. On U the switched triple sign is a constant plus the parity of three edge labels. A monochromatic clique in the edge-label graph therefore gives a monochromatic triple set. Classical graph Ramsey R(s,s)≤4^(s−1) ensures a monochromatic clique of size at least floor(r/2)+1 in 2^r vertices. For D=2 or 3, r≥c_D√m eventually, hence all such switched colorings contain a monochromatic triple set of size Ω_D(√m). Degree 0 or 1 can be treated as degree 2. This excludes this particular family from proving superquadratic log R₃(k,k)/k² even with a specially chosen switching. For D≥4 this graph-Ramsey argument is insufficient and no such exclusion is asserted.

## Next mathematical target

A successful nonlinear direction template needs high algebraic complexity on the pair-difference variables, or a different obstruction mechanism. The result is compatible with the 31-vertex cyclic witness and with arbitrary graph-based one-coordinate lifts. It gives no uniform upper bound on general three-uniform Ramsey numbers. In particular no conclusion is made on the open mixed zero/positive triple endpoint. The Boolean cube parity helper and the coefficient-bound audit in this directory are partial research artifacts, not official checker evidence. The full coefficient substitution and subspace extension remain to be formalized if useful.
