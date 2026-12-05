# Exact characteristic-uniform projective chart bound for the prefix 0,1,4

Consider every finite field Fq and every normalized degree-four projective Singer chart, with every projective generator and every affine normalization, whose initial integer exponents begin 0,1,4. Count initial chart points subject to the one-based cap aᵢ≤i³. The exact maximum over all such charts is ten.

| Range of characteristics | Exact maximum over the range | Attaining field | Attaining row |
|---|---:|---:|---|
| 2 | 9 | F8 | 0,1,4,16,39,64,156,256,439 |
| 3 | 10 | F9 | 0,1,4,13,40,102,121,273,307,364 |
| At least 5 | 4 | F131 | 0,1,4,62 |

The field F8 and F9 examples contain every point of their respective projective lines. This is a statement about normalized chart points. An integer B₃ extension may leave the chart at any stage.

## The coefficient field is forced

Let θ represent a generator of E×/Fq× in the degree-four extension E. Its projective order is v(q)=1+q+q²+q³. The plane containing 1 and θ is span(1,θ). Exponent 4 gives θ⁴=aθ+b with a,b nonzero in Fq. Each is nonzero since otherwise the projective order is at most four. Write

    z=a⁴/b³,  u=(a/b)θ.

Then u⁴=z(u+1), and u has the same projective powers as θ. Let F=Fp(z), of cardinality s. Since u has degree four over Fq, its degree over the smaller F is at least four. Its displayed quartic gives degree exactly four. In the field F(u) of cardinality s⁴, the norm gives u^(1+s+s²+s³)∈F×. Hence v(q) divides v(s), and s≤q forces s=q. **The entire base field equals Fp(z).** In particular each irreducible minimal polynomial of z determines the only possible q=p^deg(z).

Conversely, if f is an irreducible polynomial over Fp with nonzero root z, construct F=Fp[Z]/(f). Test R=F[U]/(U⁴−zU−z) for being a field and U for having projective order v(q). When both conditions hold, the powers whose U² and U³ coordinates vanish are precisely the normalized projective chart on span(1,U). Frobenius conjugate roots yield identical exponent sets.

## Fourth-rank reduction in characteristic at least five

Chart points are B₃ in projective logarithmic coordinates. Indeed, equal products of three line points are identities of products of at most three linear polynomials evaluated at θ, up to a nonzero scalar. A polynomial of degree at most three vanishing at θ is zero, and unique factorization recovers the unordered factors. The point 1 represents a missing linear factor, and equality of degrees recovers its multiplicity.

The only ordinary B₃-compatible fourth coordinates r≤64 are 13,…,64. For each, the normalized U²,U³ coefficient equations in the preceding `QuarticChartResultant.md` give a nonzero integer resultant. The 52 factorizations have 65 distinct prime divisors. The certificate proves primality with complete recursive Lucas certificates. It computes gcds of the two coefficient polynomials modulo every candidate prime, removes z=0, completely factors the gcd, and verifies irreducibility of each factor by Frobenius. Across all primes there are 196 (r,p,f) occurrences and 117 distinct (p,f) parameter candidates before the two exceptional families are considered. Four cases have both polynomials identically zero: (r,p)=(13,3),(16,2),(40,3),(64,2). No characteristic at least five has an exceptional case.

For a retained f the replay tests U⁴−zU−z over Fq. Degree four gives the exact criterion that U^(q⁴)=U in the quotient and U^(q²)−U is invertible there. The second test checks that its (q⁴−1)-st power equals 1. This suffices in conjunction with the first equality: the latter makes the quartic squarefree with factors of degrees dividing 4, so invertibility removes degrees 1 and 2. An irreducible quartic is then unavoidable.

The replay advances U one power at a time, inspecting its coefficients for each integer exponent and stopping at the first missed rank deadline or the first projective return. Even a nonprimitive U is initially retained, which gives an upper bound. The sole characteristic-at-least-five parameter with five points is F13, f=Z+4, row [0,1,4,25,44]. Its generator candidate satisfies U^1190=2∈F13 despite v(13)=2380, so no primitive chart attains this row. The record at F131, f=Z+6, has period 2265384 by checks at every prime divisor. This proves sharpness of four over the range of characteristics at least five.

## The exceptional characteristics

For p=2 and p=3 compute the four-coordinate remainders of Uⁿ in Fp[Z,U]/(U⁴−ZU−Z), before specializing Z. Multiplication by U maps (v₀,v₁,v₂,v₃) to (Zv₃,v₀+Zv₃,v₁,v₂). An exponent is universal here precisely when both final coordinate polynomials vanish identically. For p=2, the positive universal exponents through 216 are 1,4,16,64. Any six-term row therefore needs an extra nonuniversal exponent at most 216. For p=3 the corresponding list through 343 is 1,4,13,40,121, so any seven-term row needs an extra nonuniversal exponent at most 343. No prior assumption about which universal points were retained is needed.

At each nonuniversal exponent, remove powers of Z and factor the gcd of the final two coordinate polynomials. Over each prime this yields only seven distinct irreducible parameter factors. Combining them with the fourth-rank data leaves 124 distinct parameter fields and generators, 27 with an irreducible quartic. The F8 trace has its first projective return at 585=v(8), and the F9 trace returns first at 820=v(9). Their maximal rows are given above. The F8 parameter satisfies Z³+Z²+1=0, and the F9 one satisfies Z²+Z+2=0. The replay also certifies both exact orders using the prime divisors of v(q).

## Reproduction

Run `node verify_singer_uniform_014.mjs`. It uses exact BigInt arithmetic, verifies the complete prime factorizations with recursively auditable witnesses, checks every finite-field polynomial factor, computes the ordered chart traces and verifies the four required projective-order certificates. The JSON records every tested parameter, rejected and accepted alike. This all-field classification is a reproducible finite computation combined with the base-field norm argument. It does not have a complete Lean kernel receipt.
