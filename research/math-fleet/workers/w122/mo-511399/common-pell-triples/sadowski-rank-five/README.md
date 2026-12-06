# All positive integer inputs on the rational isogeny class of Sadowski’s example

Consider triples of positive integers with a<b<c. Call x a mark if x is a positive integer and (1+ax)(1+bx)(1+cx) is a square. In the entire rational isogeny class of the elliptic curve obtained from Christopher Sadowski’s D(n) example, the primitive triples and their complete sets of marks are

| a, b, c | x | Positive square root |
|---|---:|---:|
| 5, 176, 10920 | 3 | 16652 |
| 5, 176, 10920 | 3113710215 | 538604456406748654 |
| 17, 407, 1197 | 1199 | 119483728 |

Each nonprimitive solution is obtained by multiplying all three coefficients in a row by a common divisor of the displayed input and dividing the input by that divisor. Completeness concerns this rational isogeny class. Existence of a triple with six marks elsewhere remains open.

## From the published triple to a Mordell–Weil basis

Sadowski’s coefficients 30,1056,65520 give six parameters n such that the three *pairwise* products plus n are squares. Their values are 4,266436,15248601,21479364,63936324,1037903409. For the product of those three shifted factors, substitute Z=(n+69189120)/144 and Y=y/1728. The resulting equation is E given by Y²=Z(Z−p)(Z−q), with p=466830 and q=480260. The verifier halves each published point, doubles the result back, and checks two relations between the six halves. The last four halves, followed by a further point, give the following generators. [Sadowski’s example in Dujella’s errata](https://web.math.pmf.unizg.hr/~duje/diophell-errata.html)

| Generator | Z | Y |
|---|---:|---:|
| G1 | 489060 | −9781200 |
| G2 | 487179 | −8282043 |
| G3 | 483210 | −4832100 |
| G4 | 480480 | −1201200 |
| G5 | 495144 | 14445288 |

Use the full two-descent map recording the squareclasses of Z and Z−p. At a root, replace its zero factor by the product of its two differences with the other roots. At infinity both classes are one. The kernel is 2E(ℚ), and the product determines the third class. Outside the divisors of 2pq(q−p), a negative valuation of Z is even since all three factors have equal valuation. For integral Z at such a prime, at most one factor is divisible, and its valuation is even. Thus each squareclass is supported on the sign and the primes 2,3,5,7,11,13,17,19,37,59,79. The first class is positive on the real curve.

At each of these finite primes ℓ the verifier constructs the local image using torsion and abscissas with locally square product. It records valuation parity and the unit squareclass, giving two bits at odd ℓ and three at 2. The image is complete upon reaching size four at odd ℓ or eight at 2. Indeed the kernel of doubling has order four and an open formal subgroup is isomorphic to ℤℓ, so the cokernel has order 4/|2|ℓ. Membership in all eleven local images leaves 128 global pairs. The three root points and the five displayed generators span exactly those 128 pairs. The code compares the sets of bit vectors. Reduction at 23,29,31 gives group orders 24,36,40. These bound torsion prime by prime using primes of good reduction different from the torsion prime. Hence torsion has order four and is the visible group (ℤ/2)². The rank is five, and the five generators span a subgroup of odd index modulo torsion. [Full two-descent](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

## Saturating the free subgroup

Use the canonical height ĥ(P)=lim h(Z(2ⁿP))/(2·4ⁿ), where h(N/D)=log max(|N|,D) in lowest terms. The duplication polynomials are F=(N²−pqD²)² and G=4ND(N−pD)(N−qD). For H=max(|N|,D), the real locus 0≤Z≤p or Z≥q gives F≥H⁴(1−p/q)². For Z≤p with N≥D use pqD²/N²≥q/p, and for N≤D use pqD²−N²≥(pq−1)D². Direct coefficient bounds give max(F,|G|)<exp(60)H⁴. The gcd on coprime input divides the homogeneous resultant 4⁴p⁴q⁴(q−p)⁴, by the two integral resultant identities and coprimality of N,D. Consequently −420 < h(Z(2P))−4h(Z(P)) < 60 at every nontorsion rational point.

Six exact doublings of each generator and each pairwise sum give rigorous intervals for its height by telescoping this last inequality. The integer bit length bounds the final logarithm using 0.69314718<log 2<0.69314719. Polarization gives the Gram matrix. At scale 2000000 the largest sum of entrywise error radii in a row is 137327. Sylvester’s criterion on the lower matrix gives least eigenvalue greater than 0.091319. The determinant of the upper matrix is less than 11 times the scale to the fifth power. All principal determinants used in these tests are stored as integers.

Every nontorsion rational point has canonical height greater than 0.6, by the local duplication bound in [UniversalHeight.md](UniversalHeight.md). In the full rank-five lattice the open balls of radius √0.6/2 centered on its points are disjoint. Their volume therefore bounds the covolume below. Since the unit five-ball has volume 8π²/15 and the displayed subgroup has covolume less than √11, the index is less than 60√11/(π²·0.6^(5/2)) < 80.

For each odd prime t≤79, the verifier chooses five primes of good reduction ℓ≠t with v_t(#E(𝔽ℓ))=1. Multiplication by #E(𝔽ℓ)/t followed by discrete logarithm in the order-t subgroup gives a linear form on the five generators modulo t. The five rows have full rank by exact elimination. If a nontrivial linear combination were t times a rational point modulo torsion, these rows would annihilate its coefficient vector. This proves saturation at each prime which could divide the index. Together with the two-descent it proves that G1 through G5 form a basis.

## Every curve in the class

Mazur’s rational prime-isogeny theorem gives the possible odd prime degrees 3,5,7,11,13,17,19,37,43,67,163. For each degree t the verifier supplies a good prime ℓ≠t at which (ℓ+1−#E(𝔽ℓ))²−4ℓ is a quadratic nonresidue modulo t. Frobenius then has no invariant line, excluding that isogeny. The three quotients by rational points of order two retain full rational two-torsion precisely when the product of the two differences at the kernel root is a square. This follows by writing the quotient of y²=x(x²+ax+b) as y²=x(x²−2ax+a²−4b), whose quadratic factor has discriminant 16b. At the three roots the obstructing products are pq, p(p−q), and q(q−p). Their respective obstructions are odd valuation at 2, negative sign, and odd valuation at 17. Each neighbor consequently has exactly one outgoing rational 2-isogeny, its dual back to E. Its odd torsion representations are unchanged by the 2-isogeny. Finally any rational isogeny admits a decomposition into rational prime isogenies after removing a multiplication map from its kernel. The only rational isomorphism class here that has three rational finite roots is E. [Mazur, Rational isogenies of prime degree](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf)

## An explicit starting bound for all marks

Take the scaled coordinate z=Z/10, with roots 0,p₀,q₀ where p₀=46683 and q₀=48026. In a marked integral chart the images of input zero and the positive mark are u and z with z>u>q₀. An isomorphism of pointed curves acts affinely on abscissas, with positive multiplier because the leading coefficients are positive. A genus-one isomorphism can first be translated to preserve infinity. For z=N/D in lowest terms, the three ratios z/u,(z−p₀)/(u−p₀),(z−q₀)/(u−q₀) are increasing integers k,j,l. They give z>2q₀ and q₀(q₀−p₀)D²<p₀N. Thus D<z and h(Z)≤log(10N)<2log Z. Telescoping the upper duplication bound yields ĥ(P)<log Z+10. [Derivation of the denominator inequality](../../projective-grids/FixedIsogenyClass.md)

Write P=ΣmᵢGᵢ+T with torsion T, and M=max|mᵢ|. Let ω be the real period for dZ/(2Y), and u(P) the representative with |u(P)|≤1/√(Z−q) coming from integration to infinity. In the convention in the appendix of Stroeker and Tzanakis the periods and logs are doubled, since that convention uses dZ/Y. The nonzero real form L representing 2P can therefore be taken as 4u(P), with |L|≤4/√(Z−q). It is a sum of mᵢ times chosen real logarithms of 2Gᵢ plus an integral multiple of the real period; the latter coefficient has absolute value at most 2+5M. Apply David’s theorem in that appendix, with r=5, denominator 1, all Aᵢ=1000 and ℰ=e. [Explicit theorem and period conventions, pp. 17–19](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf)

These choices can be checked with coarse bounds. Translating to short Weierstrass form gives a=pq−(p+q)²/3 and b=(p+q)pq/3−2(p+q)³/27. The coefficient height h(a/4,b/16) and the height of j=256(p²−pq+q²)³/(p²q²(q−p)²) are less than 200. Each ĥ(2Gᵢ)<16. The fundamental cell area is the product of the real and imaginary periods in this rectangular lattice. The ratio of the real to the imaginary period is at most √(q/(q−p))<6 by the arithmetic-geometric mean formulas. Thus the period-area term for every chosen logarithm, including the real period itself, is at most 18π. These inequalities verify the Aᵢ and ℰ conditions even after choosing a reduced basis for the same lattice.

David’s explicit c₄ at these parameters is below 10³⁵⁰. Suppose M≥10³⁵⁰, and put t=log M. Choose B=⌈exp(1000)⌉(8M+8). Then log B+1<4t and log log B+1+h_E<t. Hence −log|L|≤4·10³⁵⁰t⁸. Since Z≤q+16/|L|², the Gram lower bound and ĥ(P)<log Z+10 give M²<10³⁵³t⁸. Already at M=10³⁵⁰ the opposite strict inequality holds, and M²/(log M)⁸ increases thereafter. This proves the required initial cap without a search assumption.

## Finite search and divisors

The independent real-logarithm certificate uses Carlson interval arithmetic, three reduced integer lattices with determinant certificates and three complete nearest-residue scans. It reduces the coefficient bound to M≤25 and gives Z≤1395627037333921958241, hence ĥ(P)<60. [Logarithm bounds and verifier](LogarithmBounds.md)

For each prefix of a coefficient word in [−25,25]⁵, the Schur complement of the remaining coordinates in the lower Gram matrix gives a height lower bound valid for every real completion. The enumeration rounds each rational entry outward and takes the endpoint appropriate to the sign of the coefficient product. Words differing only in global sign give identical abscissas. The stored twelve-decimal floors of the signed doubled angles are checked against the certified 2260-place intervals. The integer distance of their weighted sum to the nearest multiple of 10¹², less Σ|mᵢ|, gives a lower bound for the true period distance after division by 10¹². For distance ≥2⁻ᵏ the integral bound gives Z≤q+218²·4ᵏ and ĥ(P)<26+2k. Doubling kills all four torsion translates, so this pruning applies to every translate. The height cap and the prefix and distance tests leave 8686 coefficient words to evaluate in the group, including zero. The zero word contributes only torsion, whose abscissas fail z>2q₀. Four torsion translates give 34740 finite coordinates; 66 survive the two necessary rational inequalities.

At a survivor write E₀=N−p₀Dk. Since j=k(N−p₀D)/E₀ is integral, E₀ divides N(N−p₀D). Enumerate its 321357 divisors in aggregate across the survivors. Exactly 145 give an integral k≥2 with q₀Dk<N, and three make both remaining ratios integral. All three pass the square test. Taking x=gcd(k−1,j−1,l−1) yields the table above. Conversely the rational ordinate of the marked point and the square product kjl give a rational ordinate at the origin by division; the affine substitution along with this ordinate rescaling realizes precisely the recovered chart. The verifier also checks each original integer product directly. [General reconstruction proof](../EffectiveAllRationalCharts.md)

Run the three scripts from this directory with a current Node.js release.

```sh
node verify-universal-height.mjs
node verify-real-logarithms.mjs
node verify-rank-five.mjs
```
