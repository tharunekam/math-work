# All marked models in the rational isogeny class of (1,2,53)

For triples of distinct positive coefficients a<b<c, the curve y²=(1+ax)(1+bx)(1+cx) can belong to this rational isogeny class and have a positive integer input at which the product is a square only in the following primitive cases.

| a, b, c | All positive inputs | Corresponding positive square roots |
|---|---|---|
| 1, 2, 53 | 1, 8, 12, 25, 840 | 18, 255, 455, 1326, 250879 |
| 17, 26, 53 | 1 | 162 |

Every nonprimitive solution is obtained by multiplying the coefficients in one row by a common divisor of an individual input and dividing that input by the same divisor. The first model is a published five-input example. The computation covers every rational change of origin and every rationally isogenous curve. [Dujella’s question and prior examples](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

## Group and local certificates

The substitution Z=106x+106, Y=106y gives E defined by Y²=Z(Z−53)(Z−104). A full two-descent records the classes of Z and Z−53, with the product of the other differences substituted at a branch root. Positive abscissas and the signs at torsion give a positive first squareclass. Off the primes 2,3,13,17,53, the valuation parity is zero by coprimality of the differences or the common pole order. At each bad prime the verifier generates all local classes from witnessed abscissas. A locally square product guarantees a local ordinate. An open additive formal subgroup and the four rational 2-torsion points give local quotient order four for odd primes and eight at two. Each annihilating local binary character pulls back to an equation on the two global squareclasses. Exact elimination and the real sign leave a space of dimension five. The visible torsion together with P=(2,102), Q=(4,140), R=(26,234) span all 32 classes. Reduction at 5,7,11 of orders 8,12,16 gives torsion exactly (ℤ/2)². This proves the rank is three and that the three points generate a subgroup of odd index. [Two-descent background](../sadowski-rank-five/README.md)

Write p=53,q=104. For a reduced abscissa n/d, duplication gives numerator F=(n²−pq d²)² and denominator G=4nd(n−pd)(n−qd). Their gcd divides 4⁴p⁴q⁴(q−p)⁴. On the real locus F≥(1−p/q)² max(|n|,d)⁴, comparing separately Z≤p and Z≥q; both polynomials have coefficient bound less than exp(20). Thus −120<h(Z(2S))−4h(Z(S))<20 for nontorsion S. Six exact doublings and polarization bound the matrix of ĥ, in the normalization ĥ(S)=lim h(Z(2ⁿS))/(2·4ⁿ). Its least eigenvalue exceeds 0.4125235 and its determinant is less than 0.764. The calculation uses outward intervals, row sums of error radii and leading principal minors.

Every nonzero odd bad prime divides exactly one gap to order one. Translate the colliding roots to 0,u with vℓ(u)=1 and let v be the third, an ℓ-adic unit. If ℓ does not divide the reduced input numerator, its new duplication numerator (n²−uvd²)² is a unit. Otherwise its valuation is two, while the denominator 4nd(n−ud)(n−vd) has valuation at least two. Hence every double has smooth reduction there, and the gcd of each subsequent duplication is prime to ℓ. Translation preserves the gcd. At two, v₂(pq)=3. An even numerator with odd denominator gives v₂(F)≤6 by the unequal valuations of n² and pq d²; odd numerators give units. For S=2P′ a nontorsion double, Z(S)≥q and the gcd is therefore at most 64. Telescoping the lower real estimate along S,2S,… yields

    24 ĥ(P′) ≥ log(q(q−p)²/64) > 24·0.34.

Balls of radius √0.34/2 in the full rank-three Mordell–Weil lattice have disjoint interiors. Their volume gives index at most 6√0.764/(π·0.34^(3/2))<9 for the displayed subgroup. The code provides three independent reduction characters at each of the remaining primes 3,5,7. At each auxiliary good prime the rational group is reduced and multiplied by the group order divided by the test prime. When that order has valuation one, discrete logarithm in its unique subgroup of prime order gives a linear form. Three independent forms across different good primes exclude divisibility of any nontrivial coefficient combination modulo the test prime. This proves that P,Q,R form a full basis.

The isogeny calculation checks for every odd prime in Mazur’s list a good Frobenius element whose characteristic discriminant is a nonsquare. The quotients at the three nonzero rational 2-torsion points have precisely one rational nonzero 2-torsion point. The products pq and q(q−p) have odd valuation at 2 and p(p−q) is negative. These are the squareclasses deciding the two additional roots of each quotient. The unique rational 2-isogeny from each neighbor leads back to E, and its odd torsion representation is carried across by the 2-isogeny. Only E has full rational two-torsion anywhere in its class. [Isogeny argument and source](../sadowski-rank-five/README.md)

## Bounding all possible rational marks

A marked abscissa Z=N/D in lowest terms satisfies Z>2q and q(q−p)D²<pN. These follow by expressing the three integer factors as ratios (Z−e)/(u−e) from the common origin u. Hence h(Z)<2log Z, and the upper duplication bound gives ĥ<log Z+4. Write a rational point as ΣmᵢPᵢ+T for the three basis points and visible 2-torsion, and set M=max|mᵢ|. The positive least Gram eigenvalue gives ĥ>0.41 M² on nonzero words.

The initial bound M<10³⁵⁰ follows from the same explicit David estimate as for the larger rank-five curve. In its notation set r=3, all Aᵢ=1000, ℰ=e and use the form in the real period and logarithms of the three doubles. The short coefficients and the j-invariant have height below 200 by substitution of 53 and 104, each doubled height is below 7, and the real-to-imaginary period ratio is at most √(104/51)<2 by the AGM formulas. Thus the archimedean area term is below 6π. These bounds also hold after a lattice basis change. David’s constant is below 10³⁵⁰. For M≥10³⁵⁰ the same choice B=⌈exp(1000)⌉(8M+8) and |L|≤4/√(Z−q) would give M²<10³⁵³(log M)⁸, impossible. [Explicit constants and inequality](../sadowski-rank-five/README.md)

The real-logarithm certificate computes 1520-decimal outward intervals for the three doubled points. Two unimodular integer basis changes give successive word bounds 110 and 13. All 9841 nonzero words up to sign in the final cube are checked by rigorous period distances and height inequalities, giving M≤7. [Exact logarithms and finite reduction](RealLogarithms.md)

We then enumerate all 1687 nonzero words modulo simultaneous negation in [−7,7]³ and all four torsion translates. Torsion alone fails Z>208. Of the resulting 6748 finite abscissas, 13 meet the two rational inequalities. At each one, integrality of j=k(N−pD)/(N−pDk) forces the positive integer N−pDk to divide N(N−pD). The 947 divisor tests give nine integral k≥2 with qDk<N. Six candidates pass both remaining integrality tests, and every one gives an integer square. The rational ordinate at the marked point and the square factor ratio also supply a rational ordinate at the origin, ensuring the reconstructed chart is in this isomorphism class. The verifier checks each displayed product in ordinary integers. [Derivation of the rational-origin test](../EffectiveAllRationalCharts.md)

```sh
node verify-logarithms-53-104.mjs
node verify-class.mjs
```
