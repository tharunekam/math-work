# Exactly which infinite integer rows thread cubic Bose clouds through 0, 1 and 4?

Let S be an infinite subset of the nonnegative integers containing 0, 1 and 4. Assume arbitrarily long prefixes inject into affine images u log_g(θ+F_q)+v modulo M=q³−1. Here θ has degree three over F_q, g generates F_(q³)× and all parameters may change at every stage. Then

    S ⊆ {0} ∪ {4^n : n≥0}.

Conversely, this entire infinite set threads cubic Bose clouds over every sufficiently large base field q=4^m, in the sense that its residues all obey the required membership relation and any fixed prefix is injective for all sufficiently large m. It is an integer B3 set: the multiplicities of nonzero summands among three terms are base-four digits 0,1,2,3, and the count of zero summands follows from the total of three. Its counting function has order log N. Consequently the earlier logarithmic upper bound for a single cubic Bose cloud is attained.

## Reduction to a polynomial identity in fixed characteristic

Injection forces q→∞ along the growing prefixes. Because the cloud contains both 0 and 1, u is a unit modulo M. Absorb its inverse into a primitive generator x. After absorbing translation and the common multiplier, the points x^b for b in the prefix lie on an affine F_q-line avoiding zero. The line contains 1 and x, so

    R_b(x) = (x^b−1)/(x−1) ∈ F_q.

Take R₀=0. In particular t=f(x)=x³+x²+x=R₄(x)−1 belongs to the base field. The element x has degree three over F_q, so its monic minimal polynomial is X³+X²+X−t. Reduce R_b(X) modulo X³+X²+X−T to A_b(T)+B_b(T)X+C_b(T)X² over the integers. At any stage covering b one has B_b(t)=C_b(t)=0.

On any cofinal subsequence of one fixed characteristic p, the degrees of x over F_p go to infinity because its multiplicative order q³−1 goes to infinity. The degrees of f(x) go to infinity as well, since x has degree at most three over F_p(f(x)). Thus B_b and C_b are identically zero modulo p. In the ordinary polynomial ring each b in S must satisfy

    R_b(X) ∈ F_p[f(X)].

An unbounded-characteristic subsequence is impossible for infinite S. For completeness take y=x^q; the three bases 1,x,y have pairwise ratio orders going to infinity (the order of y/x is q²+q+1). As x^b lies on the line through 1,x, affine interpolation gives (y−1)x^b−(x−1)y^b=y−x. Pass to a subsequence on which every integer polynomial in x,y is either eventually zero or eventually nonzero. The eventually zero polynomials form a prime ideal; in the characteristic-zero fraction field of the quotient the same three-term recurrence vanishes at every b∈S and the base ratios have infinite order. Three consecutive terms along a fixed-step arithmetic progression cannot all vanish by Vandermonde invertibility. The characteristic-zero Skolem–Mahler–Lech theorem makes its zero set finite. Thus some fixed characteristic recurs cofinally. See also BoseChowlaIntegerThreading.md.

## The characteristic-two identity

In characteristic two f(X)=(X+1)³+1. Substituting Y=X+1, the condition becomes

    ((1+Y)^b−1)/Y ∈ F₂[Y³].

For b>0 the nonzero binomial coefficients modulo two occur exactly at the subset sums of the powers of two appearing in the binary expansion of b. This also follows immediately by multiplying the factors 1+Y^(2^j) for its nonzero binary digits. Every nonempty subset sum must therefore be 1 modulo 3. Each binary summand is 1 modulo 3, and two summands would have subset sum 2 modulo 3. Thus b is a single power of two with even binary position, meaning b=4^n. Every such b satisfies the polynomial identity. The core Lean module AnchoredBinaryPowers.lean proves both directions of the nonempty-subset criterion on any finite list of binary digit positions, and proves that its value is zero or a power of four. Its pinned checker receipt is receipts/anchored-binary-powers-kernel.json. The finite-field and recurrence parts of this note are mathematical arguments.

## Characteristic three is impossible for primitive x

The discriminant of X³+X²+X−t is −3−14t−27t², hence t in characteristic three. An irreducible cubic over a finite field of odd characteristic has square discriminant: Frobenius cyclically permutes its three distinct roots and fixes their Vandermonde product. But its constant coefficient gives Norm(x)=t, and the norm of a primitive element of F_(q³)× is primitive in F_q×. In odd characteristic a primitive element is a nonsquare. This contradiction excludes even the three normalized anchors.

## In characteristic p≥5 only the three anchors persist through unbounded fields

Work over an algebraic closure k of F_p. For b>0 satisfying the polynomial identity, substitute independent conjugate coordinates on the affine conic

    F(x,y)=x²+xy+y²+x+y+1=0.

This is the off-diagonal factor in f(x)−f(y). The projective conic is smooth: at infinity x²+xy+y² has distinct roots, and the only common zero of the affine partial derivatives is x=y=−1/3 where F=2/3. Thus its function field is a field and x has degree two as a rational map to the projective line. The identity R_b(x)=R_b(y) gives

    A x^b + B y^b = 1,   A=(y−1)/(y−x),   B=(1−x)/(y−x).

Choose a diagonal point x=y=r, where 3r²+2r+1=0. Both roots are simple and neither 0 nor 1 in these characteristics. At (r,r), F_x=F_y=3r+1≠0, so y−x has a simple zero. Define a derivation by Dx=P=x+2y+1 and Dy=−Q=−(2x+y+1); this kills F. Since D(y−x)=−P−Q≠0 at the chosen point, D(Ax^b) has a double pole there. In particular the logarithmic derivatives of Ax^b and By^b cannot coincide: if they were equal, differentiating their sum 1 forces both derivatives to be zero.

Differentiating the displayed interpolation identity and solving these two linear equations now gives

    x^(b−1) = −N/H,
    N = P y(y−x)+(P+Q)(x−1)y−b Q(x−1)(y−x),
    H = −Q(x−1)xy−P(y−1)xy+b(P y+Q x)(x−1)(y−1).

Here H≠0 in the function field by the preceding distinctness of logarithmic derivatives. The total degrees of N and H are at most three and four. Homogenize both to degree four on the projective conic. By Bézout the denominator has a zero divisor of degree eight, so the pole divisor of the quotient has degree at most eight. The rational function x^(b−1) has degree 2(b−1) for b≥1. It follows that b≤5. If b>1 then deg R_b=b−1 must be a multiple of deg f=3, so b=4. Adding b=0 and 1 gives exactly the three possibilities. This part concerns a fixed characteristic on unbounded fields; some extra individual exponents occur in particular small fields, classified separately over a finite range.

## Realizing the full set of powers

Let q=4^m, K=F_(q³), and g primitive in K. Take e=g^((q²+q+1)/3). Then e^(q−1) is a primitive cube root of unity in F_q, e³∈F_q, and e has degree three. For all sufficiently large q there is an s∈F_q× for which x=1+s e is primitive in K. To verify this, the classical primitive-element indicator expressed through multiplicative characters gives the number of primitive elements on the line 1+e F_q as

    (φ(M)/M)·(q+error),   |error|≤2(2^ω(M)−1)√q.

For each nontrivial character χ, apply Katz's estimate to θ=e^(-1) to get |Σ_s χ(1+s e)|≤2√q. For each squarefree divisor d>1 there are φ(d) characters of exact order d and their coefficient in the primitive indicator has absolute value 1/φ(d), after removing the prefactor. The error estimate follows. Since 2^ω(M)=M^o(1), the main term dominates; the divisor bound follows by separating finitely many primes below any fixed cutoff from the larger primes. The primitive element cannot be 1, so s≠0.

Put y=s e. Each x^(4^j)=1+y^(4^j) lies on the affine line 1+yF_q because 3 divides 4^j−1 and y³∈F_q. The exponent 0 also gives the point 1 there. Multiply by y^(-1) to obtain the Bose line y^(-1)+F_q. Taking logarithms to the primitive base x gives a translate of the prescribed integer powers. Any finite prefix of distinct exponents remains distinct modulo M once M exceeds its span.

The finite checker verify_anchored_bose_powers.mjs builds four binary extension fields, verifies a primitive generator, finds a primitive x on the prescribed line and tests all distinct powers 4^j before their first period. Its receipt includes q=4,16,64,256. The asymptotic existence argument uses N. M. Katz, “An Estimate for Character Sums,” J. Amer. Math. Soc. 2 (1989), 197–200, https://doi.org/10.1090/S0894-0347-1989-0965007-8.

The classification concerns one algebraic template per prefix. The unrestricted cubic-growth question for general integer B3 sets remains open.
