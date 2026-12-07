# The full Mordell–Weil group of the common elliptic quotient

For N=912056515272 the curve E: V²=U³−432N² has trivial rational torsion and free rank six. A **basis for the entire group E(Q)** consists of the positive-V points with M=342,5208,618,11742,12696,15000 from the [quotient construction](../elliptic-six-box/). Thus the specified subgroup has index one. In particular the [64 Kummer representatives](../elliptic-six-descent/) cover every rational point on E, and the coefficient restrictions derived on this basis now apply throughout the whole group. This is an arithmetic result on the minimal six-root strip; the original unrestricted existence problem remains open.

## Rank and parity

The [prior weighted-gap analysis](../../../algebra2/rank_six_audit.md) already proved rank six and certified a basis modulo rational 3-torsion on the other side of the 3-isogeny. This packet independently reproduces that rank bound and proves that the six named positive-V points generate the torsion-free quotient model used in the 64-class descent. These are two isogenous models with different rational torsion groups.

Scale (U,V) by (6²,6³) to the short model y²=x³+B, with k=N/216=4222483867=7·19·31·61·103·163, B=−432k²=−7702287843056518233648. Section 3 of Elkies–Rogers applied to this cubefree k gives a seven-row, six-column matrix over F₃, including its required row at 9 because k≡1 mod9. Its rank is three, so the Mordell–Weil rank is at most 7+6−2·3−1=6. The [independent rank packet](../global-rank-six/) gives the entries, a nonzero 3×3 minor, three independent kernel vectors, six independent mod-two characters and the argument for zero torsion. These six characters also rule out a factor two in the subgroup index.

## A bound for every possible index prime

Use the canonical height normalized as in Voutier–Yabuta, with h(P)=log max(|A|,|C|) when x(P)=A/C in lowest terms. The integer B is sixth-power-free. At every q>3 dividing k, its valuation is two, and B/q²=−3(12k/q)² is a quadratic residue since q≡1 mod3. Table 1 gives Tamagawa number 3 at all six such primes. Elsewhere above 3 it is one. Theorem 1.2(c) therefore gives, for every nonzero rational point,

    hhat(P) > log|B|/18 − (2/9)log2 − (1/4)log3 − 0.004 > 2.

For the last inequality, |B|>2⁷² and 0.69<log2<0.7, log3<1.099 suffice. Theorem 1.3 for B<0 gives hhat(T)<h(T)/2+log3/4+0.005<h(T)/2+0.28. Starting with x(P)=N/(3M), three exact doublings on this model give the bit lengths 613,520,529,474,715,721 for the larger of the reduced numerator and denominator of x(8P), in basis order. Use x(2P)=(x⁴−8Bx)/(4(x³+B)). Thus hhat(P)<(0.35·bits+0.28)/64<4 for each generator.

Equip the real Mordell–Weil space with squared norm hhat. The full lattice has minimum squared norm greater than two, so the open Euclidean ball of radius √2/2 injects into the quotient torus. Its six-dimensional volume is π³/48>27/48. Hadamard's inequality bounds the covolume of the generated subgroup by 2⁶=64. The index is the quotient of the covolumes, hence strictly less than 64·48/27<114. Every prime factor of the index is at most 113.

## Saturation

At 3 the verifier enumerates all coefficient vectors in F₃⁶ and tests whether their reductions lie in 3E(F_p). The good primes 11,13,17,29,79,181 successively leave 243,81,27,9,3,1 vectors. Only the zero vector survives. Together with the mod-two signatures this settles the first two primes.

For each of the 28 primes ℓ from 5 through 113, the certificate supplies six good primes p≡2 mod3 with ℓ dividing p+1. The group E(F_p) has order p+1 because cubing permutes F_p. Multiplication by (p+1)/ℓ sends each reduced marked point to a specified multiple of the supplied nonzero point T of order ℓ. If a combination of the six generators were ℓ times a rational point, each corresponding row of six discrete logarithms would annihilate its coefficients modulo ℓ. All 28 matrices have nonzero determinant modulo ℓ. No index prime remains.

The standalone affine generator and a separate exact BigInt Jacobian-coordinate implementation agree on 1,008 point identities at 168 prime/row tests. The latter checks primality, good reduction, the model, the reference point orders and ordinary integer determinants. Run `node generate.cjs` and compare to `certificate.json`. Run `node check-projective.cjs` and compare to `projective-receipt.json`.

References: N. Elkies and N. Rogers, *Elliptic Curves x³+y³=k of High Rank*, §3, https://arxiv.org/abs/math/0403116. P. Voutier and M. Yabuta, *Lang’s conjecture and sharp height estimates for the elliptic curves y²=x³+b*, Theorems 1.2(c), 1.3 and Table 1, https://arxiv.org/abs/1305.6560.
