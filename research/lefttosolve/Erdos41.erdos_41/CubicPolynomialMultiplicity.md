# Cubic polynomial laws and their bounded perturbations cannot enumerate a B₃ set

Let P∈ℚ[X] be a cubic with positive leading coefficient. For an integer N, consider the largest number Rₚ(N) of ordered triples (i,j,k) with N/2<i,j,k≤N yielding a single exact value P(i)+P(j)+P(k). There is a constant cₚ>0 such that, for all sufficiently large N,

    Rₚ(N) ≥ cₚ √(log log N).

If P is the cube of an affine linear form up to scalar and an additive constant, the stronger bound

    Rₚ(N) ≥ exp((log(2)/3 − o(1)) log N / log log N)

holds. In particular no strictly increasing integer sequence f(n) with f(n)=αP(n)+β+o(√(log log n)) for fixed real α≠0, β can have a B₃ range. Every bounded perturbation is covered. In the affine-cube case, any perturbation bounded by exp((log(2)/3−δ) log n/log log n) for a fixed δ>0 is excluded. The argument proves a quantitative special case of the regular enumeration alternative. General convergence of f(n)/(n+1)³ permits much larger errors.

After clearing denominators take P(X)=aX³+bX²+cX+d with integers a>0,b,c,d, and write Δ=3ac−b². Scaling P does not change representation multiplicity; Δ=0 is precisely the affine-cube case.

## An excess residue for every good prime in the non-pure case

Let Δ≠0 and take p≡2 mod 3, p>3, p∤aΔ. Write Nₚ(s) for the number of ordered triples in Fₚ³ with P(x)+P(y)+P(z)=s. The following two separate facts yield a multiplicative gain.

1. For every s, p divides Nₚ(s). Sum the indicator 1−(P(x)+P(y)+P(z)−s)^(p−1) in Fₚ. A monomial survives summation in three variables only if each exponent is a *positive* multiple of p−1: the constant monomial in any one variable sums to p=0. The total degree is at most 3(p−1). Thus the sole possible survivor has all exponents p−1. At this top degree it comes only from a^(p−1)(x³+y³+z³)^(p−1), and no term has exponent p−1 on x since 3∤p−1. Hence the indicator sum is zero in Fₚ.

2. The numbers Nₚ(s) are not all equal. Translating, scaling and adding a constant reduce the one-variable polynomial modulo p to x³+ux with u≠0. A collision at distinct x,y occurs when x²+xy+y²=−u. The quadratic form is the norm of x−ωy in Fₚ², with ω a primitive cube root of unity. Because p≡2 mod 3, x,y parameterize the entire extension uniquely. Its multiplicative norm has p+1 preimages of each nonzero value. At most two of these lie on x=y, so the polynomial is not a permutation. If A(X)=ΣₓX^[P(x)] with least nonnegative exponent representatives and ζ is a primitive p-th root of unity, then A(ζ)≠0. Otherwise the cyclotomic polynomial 1+⋯+X^(p−1) divides A, and the degree bound and A(1)=p force every coefficient to be one. But ΣₛNₚ(s)ζˢ=A(ζ)³≠0, precluding a constant count.

The average Nₚ(s) is p². Some count is therefore at least p²+p. Choose one maximizing residue at each such prime.

## Passing from local excess to repeated exact integer sums

For any modulus q, suppose a residue has T ternary triples of parameter residues mapping to it. If q≤N/8 then each residue class has at least N/(4q) representatives in the integer interval (N/2,N]. At least T(N/(4q))³ actual ordered triples give sums in this residue. All these integer P-sums lie in an interval of length at most CₚN³. The number of possible individual sums in that residue class is at most CₚN³/q+2. Thus a single exact integer sum has at least cₚ T/q² triples, with a fixed constant independent of q and N.

Take q equal to the product of all good p≤Y with p≡2 mod 3. The Chinese remainder theorem gives a residue with T/q²≥∏(1+1/p). Mertens' theorem in the arithmetic progression 2 mod 3 gives this product ≫ₚ√log Y: ∏(1−1/p)⁻¹ has this order and the extra ∏(1−1/p²) stays bounded away from zero. The omission of the finitely many primes dividing 6aΔ changes only the constant. The elementary Chebyshev bound Σₚ≤Y log p=O(Y) permits Y=c log N for a sufficiently small absolute c with q≤N/8. This gives the asserted √log log N bound. [K. S. Williams, Mertens' Theorem for Arithmetic Progressions (1974)](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

## Singular prime-power fibers for an affine cube

When Δ=0 write P(X)=a(X+b/(3a))³+e for a rational e. At primes p≡2 mod 3 not dividing 6a or the denominator of e, the target residue corresponding to 3e modulo p³ reduces by invertible affine changes to x³+y³+z³=0 mod p³. Modulo p the cube map is a permutation, giving p² triples, of which p²−1 have a nonzero coordinate. Each such nonsingular triple lifts to p⁴ triples modulo p³: lift two coordinates arbitrarily and use the invertible derivative 3x² to lift the third, choosing that coordinate to be nonzero modulo p. The all-zero residue triple lifts to p⁶ triples, because three inputs divisible by p automatically give zero modulo p³. The normalized local count is therefore exactly

    [p⁴(p²−1)+p⁶]/(p³)² = 2−1/p².

Use q=∏p³ at these primes. By the prime number theorem in progression 2 mod 3, the maximal cutoff Y with q≤N/8 satisfies Y=(2/3+o(1)) log N at the last included prime. Indeed 3Σₚ≤Y,p≡2 (mod 3)log p=(3/2+o(1))Y, and the next prime in the progression is (1+o(1))Y. There are (1+o(1))log N/(3 log log N) included primes. The logarithm of the product of 2−1/p² is their number times log 2, with bounded total correction. The exact-sum argument proves the claimed lower bound. [Prime number theorem in arithmetic progressions, MIT 18.785](https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf)

Unboundedness alone in this case requires only one good prime. Modulo p^(3k), the nonsingular and all-divisible branches give the normalized recursion Lₖ=(1−1/p²)+Lₖ₋₁, L₀=1. This already gives ≫log N repeated triples.

## Perturbed enumerations

All triples in a fixed exact P-fiber give real sums of αP+β equal to a common value. If f(n) differs from αP(n)+β by at most E on the interval, their integer f-sums belong to an interval of length 6E, hence take at most floor(6E)+1 distinct values. A B₃ range and strict monotonicity allow at most six ordered index triples for each value. Consequently Rₚ(N)≤6(floor(6E)+1). This contradicts the preceding growth rates under the stated error hypotheses. More generally the same conclusion holds whenever the bounded number of possible three-error sums is o(Rₚ(N)) on a sequence of these windows.

The companion verify_polynomial_residue_fibers.mjs exhausts the local mod-p distributions for non-pure cubics and the exact mod-p³ fibers for affine cubes at small good primes. CubicPolynomialLocalCollisions.md supplies a separate explicit pair of equal unperturbed sums in square-root windows.
