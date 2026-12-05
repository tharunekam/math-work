# Complex archimedean period of the registered Weierstrass equation

Let W be an elliptic Weierstrass curve over the complex numbers. Write P for its polynomial Ψ₂Sq. The complex factor in the registered number-field conjecture is Ω(W) = 4∫ℂ |P(z)|⁻¹ dA(z), where dA is the usual Lebesgue area. The inverse in Lean takes value zero at a root. We give bounds whose constants depend only on the three roots. They also justify that the Bochner integral is finite and strictly positive in this normalization.

The leading coefficient of P is 4. Its cubic discriminant equals 16Δ(W) and is nonzero. Thus P(z) = 4(z−a)(z−b)(z−c) with distinct a,b,c. Put

    δ = ½ min{|a−b|, |a−c|, |b−c|},     R = 1 + 2 max{|a|, |b|, |c|}.

Both constants are strictly positive. The following estimates concern the integral with its factor 4 already included.

* On the disk of radius δ about a, the two other root distances are at least δ. Away from a the density 4/|P(z)| is bounded above by 1/(δ²|z−a|). Its area integral over this disk is at most 2π/δ. The same calculation at b and c gives at most 6π/δ for their union. The finitely many roots have measure zero.
* On the part of the disk |z| ≤ R outside the three root disks, all distances are at least δ. Integrating the bound δ⁻³ costs at most πR²/δ³.
* For |z| ≥ R every root distance lies between |z|/2 and 3|z|/2, by the two triangle inequalities. The density 4/|P(z)| therefore lies between (8/27)|z|⁻³ and 8|z|⁻³. In polar coordinates the integral of |z|⁻³ over |z| ≥ R is 2π/R.

Consequently

    0 < 16π/(27R) ≤ Ω(W) ≤ 6π/δ + πR²/δ³ + 16π/R.

The estimates also give absolute integrability of the exact nonnegative density. At the complex places of an elliptic curve over a number field they apply to the coefficients after the registered embedding of the ground field. They give no value for the central L-coefficient or the rank.

## Prior work and formal scope

The local integral and the discriminant scaling are existing definitions in the registered statement and in the pinned Formal Conjectures file GlobalPeriod.lean. Tau Ceti's real-period proof already handles the one-dimensional density 1/√P on the positive locus. Its complex roots there are used to bound a real-line integral. Tau Ceti also proves positivity and finite support for its Tamagawa product. These prior declarations are credited to their authors. This note supplies estimates for the two-dimensional density in the WP statement. Its inequalities above are a paper proof. A Lean receipt must name the particular declarations verified.

[Registered definition](https://github.com/lefttosolve2/open-math-agents/blob/0fc25ebec133404b0ba28ea80a6abadb7f1953ee/statements/wp-birch-and-swinnerton-dyer-conjecture.lean) · [Pinned global-period definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean) · [Tau Ceti real period](https://github.com/TauCetiProject/TauCeti/blob/4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc/TauCeti/AlgebraicGeometry/EllipticCurve/RealPeriod/Basic.lean) · [Tau Ceti Tamagawa product](https://github.com/TauCetiProject/TauCeti/blob/4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc/TauCeti/AlgebraicGeometry/EllipticCurve/Tamagawa/Product.lean) · [LMFDB period conventions](https://www.lmfdb.org/knowledge/show/ec.period)
