# A parity change forces two independent classes in a local group

Write f(x)=x³−x, fix an integral target N, and let j be a nonzero integer. A point with pair midpoint j has

    6j r² = c−z³+z,          c=N−2j³+2j,

with pair coordinates j+r and j−r and third coordinate z. Suppose there is a rational solution integral at two with z even. Suppose also there is an odd-target rational solution integral at two with z odd and r of parity opposite to j. These points force the mod-two Mordell–Weil dimension of the corresponding elliptic curve to be **at least two**. In particular a rank-one fiber with no rational 2-torsion cannot have both sorts of point. There is no saturation or generator-index assumption. The word even refers to membership in 2Z₂ and odd to its complement in Z₂.

Put k=v₂(6j), h=⌊k/2⌋, a=2^h, e=k mod 2 and S=6j/a². Then v₂(S)=e. A rational fixed-pair point maps to

    E: y²=x³−S²x+S³c,        x=−Sz,   y=aS²r.

The discriminant is −16S⁶(27c²−4)≠0. The displayed equation is integral at two. Let E₁ be the formal subgroup at infinity of this integral Weierstrass equation. Its nonidentity points have v₂(x)<0. The group is open and has finite index. Minimality is unnecessary, since the formal neighborhood of the smooth identity exists on any integral Weierstrass model. See [Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and VII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

For y≠0 the numerator and denominator of the rational duplication formula, before cancellation, are
```
(x²+S²)²−8S³cx = S⁴((z²+1)²+8cz),       4y²=4a²S⁴r².
```
The expression in parentheses on the left is odd for z even and equals 4 modulo 8 for z odd. Thus −v₂(x(2P))/2 is exactly h+v₂(r)+1 if z is even and h+v₂(r) if z is odd. When r=0, P is itself a rational point of order two. For the even-z point P, 2P always belongs to E₁. For the odd-target point Q, h≥1 when j is even and v₂(r)≥1 when j is odd. Thus 2Q also belongs to E₁.

Both P and Q have finite 2-integral abscissas and so neither belongs to E₁. Their abscissas have different valuations: x(P) has valuation at least e+1, while x(Q) has valuation e. The secant computing Q−P has denominator of valuation e and ordinate numerator of valuation at least h+2e (or the slope is zero). Its slope has valuation at least h+e≥1. The abscissa x(Q−P)=slope²−x(Q)−x(P) therefore has valuation exactly e and is again finite and integral. It follows that the images of P,Q in E(Q₂)/E₁ are distinct nonidentity elements of order two. The finite image of E(Q) in this quotient contains (Z/2)². Its quotient modulo two has dimension at least two, giving the stated Mordell–Weil dimension bound.

## Three large even-coordinate seed fibers

The exact auxiliary affine point (−519610,−359882,571748) on Σf=210768 has three different pairings. In the table the midpoint and half-difference refer to the first two chosen coordinates. All signs use the model above.

| j | r | z | h | e | depth of the doubled seed | good finite-group orders certifying trivial torsion |
|---:|---:|---:|---:|---:|---:|---|
| −439746 | −79864 | 571748 | 1 | 0 | 5 | 3 at p=5 and 14 at p=13 |
| 26069 | −545679 | −359882 | 0 | 1 | 1 | 3 at p=5 and 32 at p=31 |
| 105933 | −465815 | −519610 | 0 | 1 | 1 | 9 at p=11 and 22 at p=23 |

Good reduction at the indicated odd primes bounds rational torsion by the displayed coprime orders. Each curve therefore needs rank at least two to yield an integral odd-target solution. A certified rank-one upper bound for any specific row closes that entire fixed-j family. The numerical data and the general valuation identity alone give no rank-one upper bound. The supplied PARI function gives the native rank input when run on the documented seeds. The separate replayer exhaustively counts points at good primes below 60, checks all three seed equations, and checks the valuation formula at 260000 formal coordinate combinations. The Lean module contains the polynomial identities and exact finite valuation residues.

When instead a known point has odd z and even r on an even-j fiber, its double lies at depth at least h+1 whereas an eligible odd-target point has double at depth h. In rank one, a known point generating the free group modulo 2 (and a checked odd torsion group) then excludes the odd target: two is invertible on the odd torsion, odd integer multiplication preserves exact positive formal depth, and arbitrary integer multiplication can only increase it. This is a separate criterion; the earlier complete j=1024 proof includes its required hypotheses.
