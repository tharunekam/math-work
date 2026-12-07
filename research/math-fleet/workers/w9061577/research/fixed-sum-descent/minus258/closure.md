# The entire signed midpoint −258 is excluded for 8782

There is no odd integral solution to Σ(x³−x)=210768 with one pair midpoint −258. Equivalently no solution to ΣP(a)=8782 has a pair of indices summing to −259. The argument gives a complete exclusion at every height. It joins the finite integral-cover calculation to three unconditional nonprincipality certificates and a local exclusion for the neutral class.

The [native Selmer export and first local tests](../../../verification/midpoint-extension/-258) at 167f81aa1e1d257bdd42a6483f81edde0efa6f0e include all seven nonneutral classes of the three-dimensional 2-Selmer group. Initial integral and square tests leave classes 1,3,5,7. The exact changes in candidate-units.json give smaller quartics (F,G) with abscissa G/F and equation w²=F for each class. Each projective matrix has nonzero determinant and the defining quartic differs only by a rational square scale, all rechecked against the originals by verify-reductions.py.

Normalize a projective argument to coprime integers s,t. The rational square w²=F(s,t) is then an integer square h. For an affine integral abscissa h divides G(s,t). Using Bézout on both the finite and infinity charts, h divides an explicit bound: at each prime at least one of s,t is a unit, and the larger valuation of the two chart bounds suffices. Trial primality checks and exact products verify the complete factorizations. Each model starts with exactly 18 candidate squares (the exponents of 2,3,43 determine them). Modular tests at 16,3,5 and 43² use F=h and G≡1548F mod gcd(3096h,m); the latter is necessary since G/F=1548z with z odd. The common unit scaling of projective representatives contributes a fourth power to both F and G, which the verifier explicitly allows.

At 43, every primitive argument where F vanishes modulo 43 must have t a unit and s≡rt, with r=20,6,5,21 respectively. Write s=43u+rt. The exact transformed quartics F(43u+rt,t)/43² reduce modulo 43 to 26t⁴,6t⁴,4t⁴,t⁴. Hence v₄₃(F) is exactly 2 whenever positive. This removes the candidates divisible by 43⁴. The remaining table is class 1 with h=1, class 3 with h=7396, class 5 with h=7396 and class 7 with none.

For classes 3 and 5 the unique primitive argument chart at 2, then at 43, puts (s,t) into integer lattices given respectively by [86,6;0,1] and [86,48;0,1]. Dividing the transported forms by exactly 7396 and applying the displayed determinant-one changes leaves a unit Thue equation in each class. The three final forms are printed in increasing s-degree below.
```
1:   [-145847, -5996, 43884, -36224, 728]
3:   [-318143, -655224, 1758, -792, -407]
5:   [-99079, 43896, 43422, 35832, -2383]
```
An integral original point would require one of these forms to take value one.

For each such quartic f with leading coefficient a, put L=|a|, C=L⁴/a, let θ satisfy the monic polynomial C f(θ/L,1)=0 and J=(L,θ) in the ring of integers of the resulting quartic field. The transcripts certify irreducibility and Norm(J)=|C|. A unit-form solution (s,t) gives α=Ls−θt∈J with |Norm(α)|=|C|. The containment (α)⊆J is then equality. Thus principality is necessary.

All three J are certified nonprincipal. The native scripts verify the exact factored ideal identity J²=(τ) and exact unit identities for two independent units. The number field has two real embeddings and one complex pair, hence unit rank two with torsion ±1. At four degree-one prime places per case, the quadratic characters of (−1,ε₁,ε₂,τ) form a rank-four matrix over F₂. The first three elements therefore already span the full unit square-class group. The last cannot be a unit times a square. If J=(α) then τ/α² would be a unit, contradiction. This proof uses no assumption that a conditional BNF class number or full unit index is correct. The four places and ranks are replayable from each transcript.

| Class | L | C | Native immutable PARI receipt | Character residue primes |
|---:|---:|---:|---|---|
| 1 | 728 | 385828352 | [ce70da4a](https://github.com/tharunekam/math-work/blob/ce70da4a0ff5f14b0665f091e51f48d3480ccc8a/research/math-fleet/workers/w9061577/verification/minus258-units/class1/u1.log) | 127,149,193,337 |
| 3 | 407 | −67419143 | [1522fcad](https://github.com/tharunekam/math-work/blob/1522fcade49f6a248b071ec5a6fd850fb2323f55/research/math-fleet/workers/w9061577/verification/minus258-units/class3/u3.log) | 167,223,229,337 |
| 5 | 2383 | −13532315887 | [3d2f3437](https://github.com/tharunekam/math-work/blob/3d2f3437ecd0668de7b037009c06e1387bb88197/research/math-fleet/workers/w9061577/verification/minus258-units/class5/u5.log) | 431,449,613,691 |

The neutral class has no integral odd-target abscissa at two. More generally, for every nonzero midpoint use e=v₂(6j) mod 2 and the [scaled model](../parity-rank/README.md) y²=x³−S²x+B, B=S³c, v₂(S)=e. When e=0, 4|c. At any integral x the ordinate is integral. If x is even then the doubling numerator (x²+S²)²−8Bx is a unit and the denominator 4y² is divisible by four. If x is odd the numerator has valuation two and y²=x(x²−S²)+B is divisible by four, so the denominator has larger valuation. When e=1, j is odd or divisible by four, so 8|c and v₂(B)≥6. At v₂(x)=0, ≥2 or 1 the doubling numerator has respective valuations 0,4,6 while the denominator has respective valuations at least 2,6,8. At x=0 the ≥2 case applies. At y=0 the double is infinity. Initially nonintegral abscissas already lie in the formal group and their doubles remain there. Thus every nonidentity double has nonintegral abscissa, whereas the desired normalized abscissa −Sz is integral. This completes all eight classes at −258.

Run `python3 verify-reductions.py` for the exact original-to-unit transport. Replay the three native GP receipts from their attached inputs for the ideal computations. Minus258.lean individually states the lattice transformations, 43-adic chart identities, residue roots and finite character contradictions. The end-to-end class argument combines these explicit finite checks and standard number-field/elliptic-curve results.
