# Nine nonisogenous positive-rank elliptic curves forced by one integral 8782 witness

Any odd integral solution x₁,x₂,x₃ of Σ(xᵢ³−xᵢ)=210768 would give nine elliptic curves over Q, pairwise nonisogenous over the algebraic closure. Each has positive rank and trivial rational torsion. Specifically, take the three signed pair-ratio Jacobians, the three signed pair-midpoint curves, and the three fixed-difference Jacobians. Their product would have rank at least nine. These are necessary geometric conditions on one integral witness. This result neither constructs the witness nor asserts that nine nonisogenous curves cannot have positive rank.

## The three signed pairs and the three midpoints

The [signed-ratio result](../primitive-ratio-torsion/bielliptic-exceptions.md) proves positive rank, trivial torsion, and distinct j-invariants for the three signed pairs. Every such invariant belongs to (−10⁻⁹,0). Its 2-adic valuation is 8+2v₂(B)≥10, with B the normalized sum of the two coprime odd ratio entries. The constituent proof excludes equal coordinates by the full r=0 rational obstruction and excludes geometric progressions by the exact bounded calculation.

For each pair put j=(xᵢ+xⱼ)/2, f(x)=x³−x, N=210768, t=6j and c=N−2f(j). The independent [513-fiber descent](../../verification/signed-pairs-65-256) and the lower signed block include every −256≤j≤256; the combined replayer is pinned at 450f60d86f96756e1dfcfb0ddd4d88e0936d8723. Thus all three |j| exceed 256. The elliptic curve with coefficients (−t²,t³c) has the visible affine rational point (−tz,t²r), where z is the third coordinate and r=(xᵢ−xⱼ)/2. [The uniform fixed-midpoint theorem](../fixed-sum-descent/parity-rank/uniform-torsion.md) gives trivial torsion, hence positive rank. Its j-invariant is −6912/(27c²−4), with v₂=6. The lower bound on |j| gives |c|≥2(257³−257)−N, so these invariants also lie in (−10⁻⁹,0), and differ from every signed-ratio invariant at 2.

The midpoints are distinct because the xᵢ are distinct. Equality of two midpoint invariants would imply f(j)=f(k) or f(j)+f(k)=N. The first forces j=k on the range in question, since f(j)−f(k)=(j−k)(j²+jk+k²−1). In the second, s=j+k is nonzero, divides N, and 3(j−k)²=4N/s−s²+4. The replayer tests all 40 signed divisors s and finds no solution, even allowing small midpoints. The [negative period-strip theorem](near-zero-isogenies.md) excludes any geometric isogeny among these six different negative invariants.

## The three differences

For r=(xᵢ−xⱼ)/2 put A=6r²−2 and K=27N²−4=1199425045244. The fixed-difference Jacobian has coefficients (6A,−2A³−K). The [uniform flex and 3-isogeny obstructions](../fixed-difference/NO-3-ISOGENY.md), together with its visible rational plane-cubic point, force positive rank. The full rational torsion is trivial. Indeed the monic cubic for a rational two-torsion abscissa must have an integral root X. Its constant has valuation two at 2. Since A is even, the linear coefficient is divisible by four and reduction mod 2 forces X even. Modulo eight this gives zero for the cubic and linear terms, versus four for the constant. Rational 3-torsion is already excluded by the stronger no-cyclic-3-isogeny theorem.

Write U=A³. The invariant equals 55296U/[32U+(2U+K)²]. At 2 the denominator has valuation four and v₂(A)=1 or 2. Thus its invariant has valuation 10 or 13. At 3, A≡1 mod 3 implies A³≡1 mod 9. Since K≡−4 mod 27, the denominator is congruent to 4(U+2)²≡9 mod 27. Thus the invariant has 3-adic valuation one. At these two potentially good primes, the same [reduction orders](../fixed-sum-descent/parity-rank/uniform-torsion.md) exclude every remaining prime torsion order: none ≥7 at 2, and no 5 at 3.

No pair difference is zero. All three absolute differences are distinct: a repetition among three distinct ordered coordinates would make an arithmetic progression j−r,j,j+r. The surface equation then reads N=3j(j²−1+2r²). Testing the 20 signed divisors j of N/3 gives no solution. For r≠0 one has A≥4 and U>0. Equality of two distinct positive difference invariants would force UV=K²/4 from
```
U[32V+(2V+K)²]−V[32U+(2U+K)²]=(U−V)(K²−4UV).
```
But UV is a perfect cube and v₉₇(K²/4)=2. Thus these invariants are distinct. All are positive and below 10⁻⁸ since (2U+K)²≥8KU and 55296/(8K)<10⁻⁸.

## Two-sided period strip

If two nonzero rational j-invariants with |j|<10⁻⁸ are different and geometrically isogenous, a model over Q of either admits a rational cyclic 3-isogeny. This extends the one-sided strip bound just enough to compare the positive and negative families. Since every fixed-difference Jacobian excludes such an isogeny, this criterion completes the nine-way geometric distinction.

Let Λ_y=Z+(1/2+iy)Z and l=1731/2000, h=13/15. Every real j with |j|<10⁻⁸ is represented with l<y<h. For q=−e^(−2πy)=−x the modular discriminant is negative, and its absolute value is at most x exp(24x/(1−x))<2x<1/100 on this interval. With Q(x)=1−240x+2160x² and T(x)=12960x³/(1−3x), the Eisenstein coefficient estimate in [near-zero-isogenies.md](near-zero-isogenies.md) bounds E₄ between Q(x)−T(x) and Q(x)+T(x). At l the exact exponential bound gives 4346/10⁶<x<4350/10⁶, and Q(4346/10⁶)+T(4350/10⁶)<−1/1000. At h one has x<27/6250 and Q(27/6250)−T(27/6250)>1/1000. Thus j(l)>10⁻⁷ and j(h)<−10⁻⁷; continuity gives the claimed representation. The arithmetic check uses alternating Machin intervals for π and positive exponential series with an explicit geometric tail.

The j-invariants in question are nonintegral and hence non-CM. A primitive complex isogeny between their lattices has cyclic kernel, defined over Q after passing to elliptic models with the respective rational invariants: Galois acts by sign on their rank-one geometric homomorphism lattice. The Mazur–Kenku classification of rational cyclic isogeny degrees gives degree d≤163, as in the preceding strip proof. Complex conjugation on the two lattices sends the scalar λ to ±λ. For a positive real scalar one has λ=a, ay=by' and d=ab for positive integers a,b. Since h/l<164/163, this forces a=b, giving identical invariants. For a positive imaginary scalar λ=2iay' one has b=4ayy' and d=ab. But
```
3−1/163 < 4l² < 4yy' < 4h² < 3+1/163.
```
Since a≤163, b/a=3. In this case λ₀=2iy' maps Λ_y into Λ_y': it sends 1 to 2(1/2+iy')−1 and 1/2+iy to (1/2+iy')−2. As λ=aλ₀ is primitive, a=1. Its degree is therefore 3. This proves the two-sided criterion. The classification and primitive-kernel details are referenced in [the original proof](near-zero-isogenies.md).

Run `python3 nine-fibers.py` for the independent rational-comparison and complete divisor checks. NineFibers.lean records the exact polynomial identities, dyadic/triadic finite calculations and strip inequalities. The analytic isogeny argument, prior native descents and rank inputs are explicitly identified mathematical prerequisites.
