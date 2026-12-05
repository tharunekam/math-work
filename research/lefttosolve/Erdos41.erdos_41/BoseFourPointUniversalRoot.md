# One characteristic-independent cubic root

The exceptional-characteristic analysis of the [four-point obstruction](BoseFourPointObstruction.md) reduces to **one identity over the integers**. For every commutative ring R, every parameter s∈R satisfying the three normalized collinearity equations F₀(s)=F₁(s)=F₂(s)=0 admits the explicit root

    G(s) = −985602221852168191049097409
           +2212342354924131270319983868 s
           +413569991319058679640859233 s²
           +1557075783265401178501258992 s³

of the denominator-cleared polynomial

    M(s,T)=(1+s+s²+s³)T³+s(1+s+s²)T²+s²(1+s)T+s³.

Concretely, M(S,G(S))=U(S)F₀(S)+V(S)F₁(S)+W(S)F₂(S) in ℤ[S]. The [integer certificate](finite-packing/BoseFourPointUniversalRoot.lean) contains all coefficients of the multipliers in factored form. Their respective degrees are 146, 58, and 167. The source verifies the equality by exact integer multiplication and coefficient normalization. Substituting s in any commutative ring proves the claimed root formula. In a field with D=1+s+s²+s³ nonzero the resulting cubic M(s,T)/D is reducible. In particular it cannot be the minimal polynomial of the degree-three t in the four-point line argument.

## Constructing the integer identity

The six earlier [linear roots](BoseFourPointLinearRoots.md) give four modular interpolation problems. For each of the four integers p, multiply the corresponding parameter factors to obtain P_p. Polynomial Chinese remaindering gives a coefficient row g_p of degree less than deg(P_p) taking the listed root values modulo each factor. Hence M(S,g_p) is divisible by P_p in (ℤ/p)[S]. Multiply the certified identity for P_p in the ideal of F₀,F₁ by its quotient. This gives coefficient rows a_p,b_p with

    M(S,g_p) = a_p F₀ + b_p F₁      modulo p.

Integer Chinese remaindering, coefficient by coefficient, gives G and preliminary rows A,B modulo H=4836449791933092869183221301, the product of the four integers. Use centered representatives for the coefficients of G,A,B. The polynomial C=(M(S,G)−A F₀−B F₁)/H has integer coefficients. Substituting the exact identity H=L F₀+R F₂ from [BoseFourPointIdentity.lean](finite-packing/BoseFourPointIdentity.lean) produces the displayed integer ideal identity with U=A+C L, V=B, W=C R.

The construction explains how to find the certificate. The resulting polynomial identity can be checked without using Chinese remaindering, primality, finite-field algebra, the six Frobenius computations, or any search. The initial reduction from four collinear powers to the three normalized minors is unchanged.
