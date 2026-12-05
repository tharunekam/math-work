# Smooth and singular reductions of the Fibonacci residual curve

Let k be an algebraically closed field of characteristic different from 2. For nonzero a,b define

    F(x,y) = ax + b/x + y + 1/y − c,
    Δ = ((c−2)²−4ab)((c+2)²−4ab).

If Δ is nonzero, every full-rank monomial pullback of F whose determinant is invertible in k is irreducible in the Laurent polynomial ring over k. Multiplicative constants in the substitution are arbitrary nonzero elements of k. If Δ is zero, there is an explicit splitting after a monomial substitution of determinant −2. This characterizes the exceptional parameters for irreducibility under all separable torus isogenies.

## The smooth curve

The quadratic in y has discriminant (c−ax−b/x)²−4. Multiplication by x² gives the product of the quadratics ax²−(c−2)x+b and ax²−(c+2)x+b. Nonzero Δ gives two distinct roots of each quadratic. These two quadratics cannot have a common root because their difference is 4x and b is nonzero. Each root is nonzero. The corresponding double cover of the projective x-line has exactly these four simple branch points. At x=0 and infinity the discriminant has poles of even order and square leading coefficient. Consequently the quadratic is irreducible, and Riemann–Hurwitz gives genus one for the smooth projective model C.

At each of x=0 and x=infinity there are two distinct points. From y+1/y=c−ax−b/x, one of the two y values has valuation 1 and the other valuation −1. Denote the four points by P_ij according to their two valuations (ord x, ord y)=(i,j) with i,j in {−1,1}. There are no other zeros or poles of x or y. In particular

    div(xy) = 2(P_++ − P_--).

For a prime ℓ different from char k, suppose x^m y^n is an ℓth power in k(C). Its four boundary valuations imply ℓ divides both m+n and m−n. For odd ℓ this forces ℓ to divide both m and n. For ℓ=2 the remaining possibility has both exponents odd. Dividing by a square would then make xy itself a square. A square root would have divisor P_++ − P_--. Such a function has a unique simple pole, hence gives a degree-one map C → P¹. This contradicts genus one.

## The monomial substitutions

Let N be any positive integer invertible in k. If x^m y^n=z^N in k(C), put g=gcd(m,n,N). Extract the gth root of the equality up to a constant gth root of unity. This constant has all roots in k. Unless N/g=1, a prime ℓ dividing N/g would make x^(m/g) y^(n/g) an ℓth power, with at least one of m/g or n/g nonzero modulo ℓ. The boundary argument rules this out. Therefore the two coordinate classes generate a subgroup of order N² in k(C)^× modulo Nth powers.

Equivalently, adjoining Nth roots of both x and y gives a field of degree N². To see this directly, the Galois group acts on the two roots by a subgroup of μ_N². A proper subgroup is annihilated by some nontrivial character. The corresponding monomial in the chosen two roots would be fixed, giving a relation modulo Nth powers that was just excluded. The Laurent coordinate ring of the power-map pullback is free of rank N² over the original coordinate ring. Its generic fiber is that field, and freeness embeds the ring in its generic fiber. It is thus a domain.

A full-rank integer exponent matrix A of determinant ±N divides the scalar matrix NI, by the integer adjugate identity (with the sign adjusted). The power-map pullback thus factors through the A-pullback. A factorization into two nonunits persists under a full-rank monomial substitution, since injectivity on lattice exponents preserves distinct support points and the only Laurent units are monomials times constants. Translations by nonzero constants can be lifted through the torus maps over k. This proves the claim for every stated substitution.

## Explicit splitting at every exceptional parameter

When Δ=0 choose A²=a, B²=b and e ∈ {1,−1} such that −c=2AB+2e. Set x=uv and y=u/v. Clearing the unit uv gives

    uv F(uv,u/v) = a u²v² + u² + v² + b − c uv
                 = (Auv+B+i(u+ev))(Auv+B−i(u+ev)),    i²=−1.

Both factors have at least two distinct nonzero terms because A and B are nonzero. This works also when the original curve is already reducible. In the singular cases the quadratic cover need not have genus one.

On a singular fiber with ab≠1, exactly one of the two discriminant quadratics has a double root. Indeed, simultaneous vanishing of their discriminants forces c=0 and ab=1. The other quadratic has two simple branch points. The original curve is thus irreducible and its smooth projective normalization has genus zero. The four distinct boundary points and their simple valuations remain. The simple valuations of y rule out y being a square, so the substitution y↦y² alone preserves irreducibility even on these singular fibers.

More generally, on this rational normalization, a degree-zero divisor is principal. The boundary valuations show x^m y^n is an Nth power precisely when N divides both m+n and m−n, for N invertible in k. For sufficiency divide the divisor by N, take a function with that divisor, and absorb a constant in k. For even N the only nontrivial exponent class modulo N is (N/2,N/2). It follows that for an isogeny x=u^d v^e, y=u^f v^g of separable degree, the pullback splits precisely when d+f and e+g are both even. In lattice terms, the only new fractional character in the function field is (xy)^(1/2). For a fixed N divisible by the determinant, the generic pullback algebra decomposes in the character monomials indexed by its enlarged exponent lattice modulo the original one. Kummer theory gives an extra component exactly when that lattice contains the half-character (1/2,1/2). After substituting u,v this is exactly the displayed parity test. In the split case there are two components. In the displayed determinant-two example, each bilinear factor is irreducible when c≠0: the determinant of its coefficient matrix is AB+e=−c/2, ruling out a product of one factor in u and one in v.

## Application to the original residual

For φ=(1+√5)/2, x=φ^s, y=φ^(2t), ε=(−1)^s, δ=(−1)^t, take a=√5, b=−ε√5 and c=5n+2δ. Then F(x,y)=−5(n−F_s−F_t²). In characteristic zero, n≥5 gives c≥23 while every root of Δ has complex absolute value at most 2+2√5. The two-dimensional residual remains irreducible after restricting s,t to any full-rank affine lattice of indices with fixed parities. This gives a boundary-divisor proof of the characteristic-zero conclusion reported by the scheduled W47 research run. It also determines precisely which finite-field parameters make the base curve split after a separable isogeny. Outside characteristics 2 and 5, the list is cut out by the explicit integer

    ((5n+2δ−2)²+20ε)((5n+2δ+2)²+20ε).

The statement concerns symbolic full-rank factorizations. The actual primality of an integer residual, individual specializations, and rank-one restrictions require additional arguments.

For the genus-one divisor criterion see Silverman, *The Arithmetic of Elliptic Curves*, Chapter III, Proposition 3.4. For the finite Kummer pairing see the [Leiden local-fields notes, §7.3](https://websites.math.leidenuniv.nl/algebra/localfields.pdf). The Galois character argument above gives the particular degree statement used here.
