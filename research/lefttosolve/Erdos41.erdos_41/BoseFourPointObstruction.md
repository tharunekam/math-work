# The first four ranks of the 15-point optimum cannot lie in a cubic log line

Let k be any field, let L/k be any extension, and let t∈L have degree three over k. Then the four distinct elements

    1, t⁴, t⁵, t²³

cannot lie on one affine k-line. In particular the integer row [0,4,5,23], the opening of the unique rank-15 cubic-deadline minimizer, cannot embed injectively into any cubic Bose–Chowla logarithmic template by an affine cyclic unit change in any finite field. The same holds for an arbitrary cyclic input multiplier as long as the four images are distinct. This is a four-point finite obstruction, independent of the asymptotic [integer threading theorem](BoseChowlaIntegerThreading.md).

The three-point opening [0,4,5] *can* be realized. In F₂₇=F₃[g]/(g³+2g+1), g is primitive. For θ=g+g², the exponents of θ, θ+1, θ+2 with logarithm base g are 10, 6, 11 modulo 26. Subtracting 6 produces 4, 0, 5. Thus four is the first impossible prefix length for this particular row.

## Reduction to one parameter

If the four powers lie on a line, then U=(t⁵−1)/(t⁴−1) and (t²³−1)/(t⁴−1) belong to k; the denominators are nonzero by distinctness. Put w=U−1. The polynomial T⁵−1−U(T⁴−1) vanishes at t, and removing the T−1 factor gives the monic quartic

    T⁴−w(T³+T²+T+1).

The cubic minimal polynomial of t divides this quartic. The complementary monic linear factor is T−s for some s∈k. Evaluating at s gives s⁴=wD, where D=1+s+s²+s³. Here D≠0 because otherwise s⁴=0 and D=1; also s≠0 because s=0 would give w=0 and the quartic T⁴. Polynomial division now gives the required irreducible cubic

    m(T) = T³ + [s(1+s+s²)/D] T² + [s²(1+s)/D] T + s³/D.           (1)

We show this cubic must be reducible.

## Three integer polynomials and the exceptional characteristics

In the basis (1,T,T²), let v_i denote the numerator coefficient vector of D^i T^i modulo m. Starting from v₀=(1,0,0), the exact recurrence is

    (a,b,c) ↦ (−s³c, Da−s²(1+s)c, Db−s(1+s+s²)c).

Put R_i=v_i−(D^i,0,0). The exponent-23 line condition forces all three two-by-two minors of R₄,R₂₃ to vanish. Divide each minor by every possible factor s, s+1 and s²+1; none vanishes at an allowed parameter because s≠0 and D=(s+1)(s²+1)≠0. The resulting integer polynomials F₀,F₁,F₂, taking coordinate pairs (0,1),(0,2),(1,2), have degrees 55,55,34.

The [exact certificate](bose-four-point-certificate.json) gives two integer polynomials A and B of degrees 33 and 54 with the identity

    A F₀ + B F₂ = 4836449791933092869183221301
                 = 7 · 13 · 102543251 · 518296420223235061.              (2)

The verifier reconstructs the minors from the recurrence, checks this identity by integer convolution, and validates complete group-order primality certificates for the four primes and their smaller supporting primes. Thus characteristic zero is excluded. In positive characteristic it remains to consider exactly the four prime divisors on the right.

## Reduction checks in the six remaining parameter fields

For each prime p in (2), compute gcd(F₀,F₁,F₂) over F_p and factor it. Its roots are all roots of the monic irreducibles in the table. For a listed factor f put K=F_p[S]/f, let s be the class of S, and q=|K|. Every possible parameter in any ambient field k gives an embedded copy of this K in k. A reducible m over K remains reducible over k.

| p | f(S) over F_p | Result in K[T]/m |
|---|---|---|
| 7 | S+5 | T^(q³)≠T |
| 13 | S+6 | T^(q³)≠T |
| 102543251 | S+46443394 | T^(q³)≠T |
| 102543251 | S+79187456 | T^(q³)≠T |
| 102543251 | S²+79455653S+42889320 | T^q=T |
| 518296420223235061 | S+281289289506351748 | T^(q³)≠T |

If m were irreducible its quotient would be a field of q³ elements and T^(q³)=T. The fixed field of the q-th power map would have exactly q elements, so the degree-three element T would satisfy T^q≠T. Each table row violates one of these necessary properties. This contradicts (1) in every characteristic.

For the finite logarithmic application, absorb the cyclic input multiplier into the power t of a primitive generator and absorb the translation into the scalar of the line. In a cubic finite extension, either t has degree three or t belongs to the base field. In the latter case the two distinct elements 1,t⁴ determine the base-field line through zero. A nonzero scalar multiple of θ+F_q with θ∉F_q is disjoint from zero and cannot equal that line. Thus the obstruction also covers nonunit multipliers with injective images. For a nonunit *output* multiplier, its gcd with q³−1 would divide all differences of the normalized row, hence divide both 4 and 5; it is therefore a unit after all.

## Reproduction

```sh
node verify_bose_four.js bose-four-point-certificate.json
```

The independent verifier uses integer coefficients, elementary Euclidean division, full order certificates for the primes, and repeated squaring in the two finite quotient rings. It checks the quadratic factor by its discriminant. The [receipt](receipts/bose-four-point-obstruction.json) records the exact six outcomes. The optional SymPy generator `generate_bose_four.py` reconstructs (2) and the factor data. The finite computation and the field argument above are independent of Lean and make no unrestricted claim about integer B₃ sets.
