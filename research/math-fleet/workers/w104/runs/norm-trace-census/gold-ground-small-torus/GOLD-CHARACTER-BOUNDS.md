# Gold ground exponents against a non-dyadic unit-circle representative

Write q=2^m for even m≥2, b for the ground exponent modulo q−1 and r for an odd positive unit-circle representative modulo q+1. Replacing r by −r preserves every conclusion by postcomposing with the q-power Frobenius. This note classifies the four fixed exponents b=5,17,65,257 at all odd representatives through 511 and gives a separate explicit exclusion for arbitrarily large b and r.

## Exact classification through 511

Among powers satisfying the specified two residues, the complete list of four-uniform permutations for odd 1≤r≤511 is as follows. Each listed congruence is taken modulo q+1. Simultaneous compositional inversion gives the reciprocal cases.

| Ground exponent b | Complete list of even half-degrees and torus residues |
|---|---|
| 5 | m=2, r≡±1; m=6, r≡±4 |
| 17 | m=2, r≡±1; m=6, r≡±1 |
| 65 | m=2, r≡±1; m=10, r≡±1 |
| 257 | m=2, r≡±1; m=6, r≡±4; m=14, r≡±1 |

For each b=1+2^c the derivative on K=GF(q) has uniformity 2^gcd(c,m). The permutation criterion requires m/gcd(c,m) odd. Consequently four-uniformity for even m requires gcd(c,m)=2 and m≡2 mod 4. At m=2 all four b restrict to the same ground exponent. At m≥6 and r=1 the all-degree result at 600cca438ae0db02c08c538d48a7e0c02d306929 requires c≡m/2+1 modulo m, and that exact normalized exponent is Bracken–Leander. At r=−1 apply conjugation. The remaining half-degree-six coincidences are precisely the ordinary Frobenius rotations of the same classical family. The actual maxima are in the finite scans.

At r odd, set F(z)=z^((b−r)/2) Hᵣ(z), where H₀=0,H₁=1,Hᵥ₊₂=Hᵥ₊₁+zHᵥ. The trace-one construction and the eight-character pencil are derived in ground-five/GROUND-FIVE.md. For each of b=17,65,257 and r≤511, the largest rank sum is 1512 and the largest regular-endpoint correction is seven. The sign sum A vanishes exactly at r∈{1,15} for b=17, at {1,65} for b=65 and at {1,255} for b=257. The second exception in each pair is a multiple of five, so is a nonunit modulo q+1 when m≡2 mod 4. Away from these two positions the explicit bound 8N≥q−1−1512√q−7 is positive at m≥22. The b=5 computation and its distinct r=9 treatment are in ground-five/GROUND-FIVE.md.

For the eligible smaller m=6,10,14,18 we found 1876 further positive representative tests across the three extra b values. Each is recorded as six actual inputs with a common derivative, giving 11256 independently evaluated original values. At m=10,14,18 every eligible b has only r=1 left after nonunits and the direct tests are removed. For b=65 the ground uniformity is already 64 in m=6,18. At m=6 the six residual residues for b=17 have full maxima 4,12,8,8,12,4 in order r=1,14,16,49,51,64. The b=257 ground residue there equals that of b=5. For m=2 direct enumeration gives the first case in each row. The canonical nonnegative exponents in fixed-gold/small-fields.json use residues modulo q²−1.

## A growing simultaneous range for every even weight-two b

Let b=2^a+2^c with c>a≥1, and let r≥3 be odd. If the ground restriction permits four-uniformity, then gcd(c−a,m)=2 and T=Tr_(K/GF(4)) has T(1)=1. Its derivative image at increment one consists of all y with T(y)=1, each with four original ground inputs. This follows because the image of x^(2^a)+x^(2^c) is the trace-zero subspace: both the kernel size and the trace condition follow from the binary Frobenius difference.

For a trace-one z the two conjugate roots of X²+X=z have the same norm z. Their original derivative is z^h Hᵣ(z), where 2h≡b−r modulo q−1. Test its square instead. The target condition T(y²)=1 is equivalent to T(y)=1 and the squared trace-one derivative equals the Laurent polynomial
```
G(z)=z^(b−r) Hᵣ(z)².
```
Every monomial of G has odd exponent, since b is even and r is odd. Its least and greatest exponents are b−r and b−1. For odd r≥3 the constant and highest coefficients of Hᵣ are both one and are in distinct degrees. Thus each εz+λG(z) with λ≠0 retains an odd-order pole after Artin–Schreier reduction: no two of G's exponents can be related by multiplication by two, and adding εz can cancel at most one. Its rank is at most max(b,r)−1. Indeed, with two poles the rank equals the sum of their orders, bounded by r−1. With just the pole at infinity the rank is at most b−2. The separate εz phase has rank zero. The constant character is the sole constant phase. Therefore
```
8N ≥ q−8−6(max(b,r)−1)√q.
```
In particular, whenever max(b,r)≤√q/6 and m≥6, there is a six-input physical fibre. Both b and r can vary with m. The estimate applies to any simultaneous Frobenius normalization satisfying the hypothesis and to its reciprocal.

For an odd weight-two ground exponent b=1+2^c, the same test without squaring works with F. If r≥b+5 is odd, then k=(r−b)/2 is ≥3. The constant and linear coefficients of Hᵣ are one. For k odd a pole of order k survives; for k even the odd pole of order k−1 survives because twice that exceeds k. If 3≤r<(b+1)/2 and b≥17, the two consecutive exponents (b−r)/2 and (b−r)/2+1 both occur above half the highest degree (b−1)/2. One is odd and greater than one; no even exponent can reduce to it. In either region the trivial character is the only constant phase, proving failure of four-uniformity for all sufficiently large eligible even half-degrees at every fixed pair. The same pencil program computes the explicit rank and endpoint bound for each such pair.

fixed-gold/physical.csv gives b,m,mod,eta,r,d,n,y and six original inputs, with the basis conventions of ground-five. Running `node fixed-gold/check.mjs` repeats the character reductions, trace tests, original tower exponentiations and the residual full scans.
