# An explicit infinite family with rational points and integral local points at every prime

For every positive integer m, put t=280m and take the rational point (U₁/C,U₂/C,U₃/C) described below on Σ(x³−x)=210768. For every signed pair of its coordinates the associated ratio curve has an affine integral point over each Z_p, an affine rational point over Q, and a torsion-free positive-rank Jacobian. The corresponding Z₂-point has odd coordinates. The positive ratio U₂/U₃ takes infinitely many different primitive odd values. The earlier real-strip theorem makes the associated Jacobians pairwise geometrically nonisogenous once repeated unordered ratios are removed. For this one positive projection the full conclusion already holds at t=40m. The construction supplies rational points and locally integral points. An integral witness for 8782 still requires three odd **integers** on the affine surface.

## Tangent formula

Let a=(−72,−67,96) and v=t(−135,121,17)+(−137,−82,117). Both direction vectors are perpendicular to (15551,13466,27647), the gradient of the cubic at a. Put C=Σvᵢ³, K=Σaᵢvᵢ² and Uᵢ=aᵢC−3vᵢK. Substituting a+s v into the affine cubic gives s²(3K+sC). The other intersection point is exactly (U₁,U₂,U₃)/C. In particular
```
Σ(Uᵢ³−UᵢC²) = 210768 C³.
```
The coefficient vectors for C,U₁,U₂,U₃, listed in increasing powers of t, are
```
[-1521108, -4462494, -10990722, -683901]
[-90938076, -267439776, -525245469, -868247343]
[-18067836, 241880190, 524608608, 868162656]
[25167564, -69427848, -211408815, 49881057].
```
For t≥40, C<0 and U₁<0, whereas U₂,U₃>0. Their pair sums are nonzero on this range. For U₁+U₃ this follows termwise from its coefficients. For U₁+U₂ all four coefficients are negative. The rational function U₂/U₃ is nonconstant: its values at 0 and 40 differ, as checked by integer cross multiplication. A nonconstant ratio of two cubics takes each value at most three times among positive integers t. Hence U₂/U₃ produces infinitely many distinct unordered ratios. At t=280 the reduced pair is (530530656882349,29955419376059).

At t=0 all four polynomial values are 4 mod 8 and C is a unit at 5 and 7. Thus at t=280m every Uᵢ/C is a 2-adic unit and is integral at 5,7. At t=40m the first two properties remain. For a pair i,j let g=gcd(Uᵢ,Uⱼ)>0 and let u=Uᵢ/g,v=Uⱼ/g. These are primitive odd integers. The pair-ratio equation has a visible rational point with X=g/C,Y=−Uₖ/C for the omitted coordinate k. Simultaneous negation of u,v and X can be used to normalize u+v>0.

## Integral local points beyond the fixed primes

The local criterion in [primitive-ratio-local](../primitive-ratio-local/README.md) says that a primitive odd pair has an affine Z_p-point at every prime exactly when no prime divisor of B=u+v is inert in the following sense: z³−z−210768 has no zero modulo p. The finite-field argument and the odd dyadic Hensel lift in that proof also apply to signed u,v since the signs do not enter their modular hypotheses.

For p∤C, the displayed rational solution already has both coordinates in Z_p. Equivalently, if p divides a raw pair sum Uᵢ+Uⱼ then homogeneity gives (Uₖ/C)³−(Uₖ/C)=210768 mod p. For p|C a local obstruction would require p|B, hence p|Uᵢ+Uⱼ. The Lean and finite replayers exhibit integer-polynomial Bézout identities for each C,Uᵢ+Uⱼ. Their constant right-hand sides have these exact factorizations, with L=268309961701373036633:
```
omitted 1:  2^4  ·3^2  ·29^4·139  ·163^3·6977·L
omitted 2:  2^19 ·3^10 ·7^3 ·29   ·139  ·6977·L
omitted 3:  2^4  ·3^3  ·5^3 ·29   ·139^4·6977·L.
```
The normalized chart at p=2 already gives an odd point. At 3 the univariate cubic has the root zero. At 29,139,163,6977,L it has the respective explicit roots 24,96,56,3591,81068105449397750045. The congruence modulo L implies the required congruence at every one of its prime divisors; no primality assumption on L occurs. At 5 and 7 the denominator C(280m) is a unit. For the positive projection omitting coordinate 1, neither 5 nor 7 occurs in the Bézout constant.

Every resulting ratio has rational points without a rational flex, so the rational hyperplane class minus three times the visible point is nonzero modulo three in its Jacobian. Its rank is positive. Since each ratio curve is integral locally at five, the [diagonal 2-torsion argument](diagonal-obstruction.md) applies, and the odd-torsion exclusion finishes. See [the signed-family proof](bielliptic-exceptions.md) for the finite arithmetic and rank/isogeny deductions.

Run `node tangent-family.mjs` and compare with tangent-family.json. The exact integer comparison uses ten separate arguments for polynomial assertions of degree at most nine. TangentFamilies.lean provides polynomial-identity, Bézout, finite-root and nonconstancy lemmas for the same coefficients. Its kernel receipt is separate from the finite replay.
