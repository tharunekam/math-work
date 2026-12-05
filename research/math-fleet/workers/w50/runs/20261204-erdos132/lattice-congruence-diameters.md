# Congruence diameters and the height of a lattice counterexample

Let A be n≥2 integer points, D its Euclidean diameter in the given square lattice, and R its number of positive lengths with at most n unordered realizations. Then

    R log D ≥ Σ_{p≤√(n−1), p≡3 (mod 4)} log p = (1/2+o(1))√n.

Thus every sequence of configurations with log D=o(√n) has an unbounded number of rare lengths, even at stretched-exponential coordinate scale. If R≤r, the diameter of every integral representative must reach exp((1/2+o(1))√n/r). For example D≤exp(n^β) with fixed β<1/2 gives R≥(1/2+o(1)) n^(1/2−β). These are ordinary mathematical deductions.

**Why a congruence maximum is globally rare.** Fix a prime p≡3 modulo 4 and any k≥1 such that p^(2k)<n. Partition A by both coordinates modulo p^k. Some class contains a pair of distinct sites. Among all pairs internal to any one class, choose the largest squared distance s. Its endpoints differ by coordinate multiples of p^k, so p^(2k) divides s. For integers x,y and p≡3 modulo 4, p|(x²+y²) implies p|x and p|y because −1 is a quadratic nonresidue. Iteration gives p^(2k)|(x²+y²) if and only if p^k divides both x and y. Consequently **every** pair in A of square s is internal to one of the residue classes. In each such class C realizing s, these pairs are diameter pairs of C. The planar diameter bound (Hopf–Pannwitz) gives at most |C| unordered realizations, including classes of size two. Summing over disjoint classes gives at most n globally.

Equivalently, every congruence maximum is rare whenever membership in a common bucket depends only on the pair's squared length. The same reasoning works with products of powers of the indicated primes.

For every p≤√(n−1) congruent to 3 modulo 4, some rare squared length is divisible by p². The product of all R rare squared lengths is an integer, is at most D^(2R), and is divisible by the product of all those p². Taking logs gives the first inequality. More strongly it is divisible by the square of the least common multiple of all powers p^k≤√(n−1) for these primes. The weighted prime number theorem in the progression 3 modulo 4 yields the asymptotic. The finite inequality is independent of any analytic estimate. For the prime input see Bennett, Martin, O'Bryant and Rechnitzer, [Explicit Bounds for Primes in Arithmetic Progressions](https://personal.math.ubc.ca/~andrewr/pubs/EBPAP.pdf). The other geometric input is the planar diameter bound already proved in W50's DiameterCount module.

# All similarity classes of rank-two lattices

Let a fixed rank-two Euclidean lattice have squared norm on integer coordinates Q(x,y)=αx²+βxy+γy². There are two cases.

* If the rational span of α,β,γ has dimension at least two, each realized lattice length uses at most two unoriented displacement directions, regardless of lattice height. Choose a rational linear functional f on that span for which (f(α),f(β),f(γ)) is not proportional to (α,β,γ); this is possible because the rational coefficient vectors of a basis expansion span a space of dimension at least two. Displacements giving the same original Q-value also give the same value of Q′(x,y)=f(α)x²+f(β)xy+f(γ)y² by rational linearity. In real coordinates making Q Euclidean, Q′ is a nonscalar symmetric quadratic form. Diagonalizing it, prescribed values of Q and Q′ uniquely determine both squared coordinates. This gives at most four signed vectors, hence two unoriented directions. The displacement-direction-excess.md result then gives R≥n/2−o(n). This consequence is uniform over these lattice shapes.
* If the span has dimension one, rescale lengths so that the squared norm is a positive definite primitive integral form Q(x,y)=ax²+bxy+cy². Write Δ=b²−4ac<0. At any odd prime p coprime to 2aΔ where Δ is a quadratic nonresidue, Q(x,y)=0 modulo p forces x=y=0 modulo p, by completing the square. Thus the preceding proof applies to every such prime, with D measured in the rescaled norm. For each **fixed** form Q these primes occupy half the reduced residue classes for the corresponding nontrivial quadratic Dirichlet character, up to finitely many exceptions. The prime number theorem in these progressions gives the same (1/2+o_Q(1))√n lower bound for R log D. Uniformity in a varying discriminant is not asserted.

No intrinsic height bound on an unrestricted set follows here. A sufficiently large rare squared length can be divisible by arbitrarily many inert primes.

# Residue fields and polynomial coordinates

The geometric part in fact holds for every planar configuration A, with its real coordinate ring T generated over the integers by its Cartesian coordinates. For every unital ring homomorphism ρ:T→F_q such that −1 is not a square in F_q and q²<n, at least one rare squared length s has ρ(s)=0. Reduce the n labelled sites in F_q², take a largest original squared distance among colliding pairs, and repeat the bucket-diameter proof. Thus the product of all the rare squared lengths belongs to the kernel of every such ρ. The real order is used only to choose the maximal original distance; the homomorphism need not preserve order.

This yields two applications.

1. Fix a number field F with a real embedding, of degree h. Suppose the point coordinates lie in its ring of integers, in that embedding, and H≥2 bounds the absolute values of **every conjugate of every coordinate difference**. For any odd prime ideal 𝔭 inert in F(i)/F and away from its ramified primes, −1 is a nonsquare modulo 𝔭. If N𝔭≤√(n−1), the same bucket witness gives 𝔭²|(s) for some rare squared length s; both coordinate differences of the witness lie in 𝔭. Distinct prime ideals contribute multiplicatively to the norm of the product of rare squared lengths. Since each |N_F/ℚ(s)|≤(2H²)^h, this gives

       R h log(2H²) ≥ 2 Σ_{N𝔭≤√(n−1), 𝔭 inert} log N𝔭 = (1+o_F(1))√n.

   The asymptotic follows from the prime ideal theorem and the Chebotarev density theorem for the nontrivial quadratic extension F(i)/F, by partial summation. In particular log H=o(√n) suffices for every fixed real number field. The bound covers algebraic coordinates whose real geometry is not a discrete lattice. See [Milne, Class Field Theory, Theorem V.3.23](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf).

2. Let the coordinates be integer polynomials of total degree ≤d≥1 in an arbitrary number of algebraically independent real parameters. This includes linear combinations of arbitrarily many independent real parameters. Consider a prime p≡3 modulo 4 with p²<n. Suppose that for each distinct pair of sites, at least one of the two coordinate-difference polynomials has some coefficient nonzero modulo p. For every evaluation of the parameters in F_p, the ring-homomorphism observation shows that the product of the R rare squared-length polynomials vanishes. Algebraic independence ensures each real squared length corresponds to a well-defined polynomial. Each squared-length polynomial is nonzero modulo p: if the polynomial identity f²+g²=0 held with at least one of f,g nonzero, then −1 would be a square in the rational function field F_p(T₁,…,T_m), which is impossible. For example, compare the leading coefficients in any monomial order if both f and g are nonzero. Their product is thus a nonzero polynomial of total degree at most 2dR. A nonzero polynomial of total degree less than p cannot vanish on every point of F_p^m, by induction on the number of variables. Consequently

       R ≥ p/(2d).

   For example, suppose all coordinate-difference polynomial coefficients have absolute value at most H_n, with H_n=o(√n). By the prime number theorem in the progression 3 modulo 4 one may choose p=(1−o(1))√n and H_n<p<√n. This gives R≥(1−o(1))√n/(2d), uniformly in the number of parameters, without any bound on their real values. A bounded common coefficient alphabet and bounded polynomial degree therefore force at least order √n rare lengths even when the parameter count grows. The degree and coefficient conditions concern a chosen presentation, not an assertion about arbitrary real configurations.

The polynomial-coordinate bound has a height-sensitive strengthening. Suppose d≥0 bounds the total degree of each coordinate polynomial and H≥1 bounds the absolute value of every coefficient of every coordinate-difference polynomial. Put X=√(n−1). Uniformly in d,H and in the number of parameters,

    R (d + log H) ≥ (1/2−o(1))√n.

For each rare square choose one representative displacement (f_i,g_i) and let c_i be the positive greatest common divisor of all coefficients of these two polynomials. The displacement is nonzero, so 1≤c_i≤H. For every p≡3 modulo 4 with 2dR<p≤X the rare-square product vanishes on all of F_p^m and has degree strictly less than p. It must therefore vanish as a polynomial modulo p. At least one factor f_i²+g_i² then vanishes identically, and the nonresidue argument forces every coefficient of both f_i and g_i to vanish modulo p. Hence p divides c_i. Multiplying the distinct primes yields, whenever 2dR<X,

    R log H ≥ θ(X;4,3)−θ(2dR;4,3).

The prime number theorem gives θ(Y;4,3)=Y/2+o(X) uniformly for 0≤Y≤X: split into Y bounded and unbounded, or take the supremum of the error on [0,X]. Rearranging proves the assertion. If 2dR≥X, the result follows immediately from dR≥X/2. Thus degree plus logarithmic coefficient height o(√n) suffices for divergence, even with an unbounded number of independent real parameters.

# Counting evaluations where both displacement coordinates vanish

The polynomial estimates can be improved by using both components of a representative rare displacement. For any family of homomorphisms to a fixed anisotropic F_q with q²<n, the parameter space is covered by the zero sets of the rare squared lengths. If the representative displacement for a rare length is (f_i,g_i), its zero set consists exactly of evaluations where **both** f_i and g_i vanish. This observation gives the following sharper bounds.

* If for each rare label at least one of its two coordinate polynomials is nonzero modulo p, choose such a component, of degree ≤d. The product of the R chosen nonzero polynomials vanishes at every parameter evaluation; its degree is ≤dR. Therefore **p≤dR**. Consequently the content argument above needs only dR<p, and the improved uniform inequality is

      R (2 log H + d) ≥ (1−o(1))√n.

  Indeed if dR<X, all inert primes dR<p≤X divide the product of the common coefficient contents. Thus R log H≥θ(X;4,3)−θ(dR;4,3)=(X−dR)/2+o(X). The complementary case dR≥X is immediate.

* Suppose the coordinate polynomials are affine linear in m≥2 parameters. At a fixed eligible p let B count the rare labels for which **no** representative pair has linearly independent slope vectors for its two coordinate polynomials over F_p. Assume every rare label has a representative with at least one nonzero affine coordinate polynomial modulo p. Each of the R−B labels with independent slopes has at most p^(m−2) zero evaluations because two independent affine equations cut an affine space of codimension two. A label in B has at most p^(m−1) by one nonzero affine equation. Covering all p^m evaluations forces

      R + (p−1)B ≥ p².

  In particular when every nonzero site displacement has two linearly independent coordinate slopes modulo eligible p=(1−o(1))√n, the count is R≥(1−o(1))n. A sufficient p-independent condition is that each nonzero displacement has a nonzero integral 2×2 slope minor, with all slope coefficients bounded in absolute value by H=o(n^(1/4)). Such a nonzero minor has magnitude ≤2H²<p for the chosen primes, so it stays nonzero upon reduction. The number of parameters may vary with n.
