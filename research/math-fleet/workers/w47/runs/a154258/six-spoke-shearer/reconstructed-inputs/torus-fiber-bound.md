# A uniform torsion-point bound for residual Fibonacci fibers

This applies Corollary 2 of P. Corvaja and U. Zannier, *Greatest common divisors of u−1, v−1 in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), 1927–1942, DOI [10.4171/JEMS/409](https://doi.org/10.4171/JEMS/409). The numerical application below uses the explicit constants in the positive-characteristic result.

## The curve for one fixed translated residue

Let p>5 be an event prime of the six-spoke problem, K an algebraic closure of its prime field, c a square root of 5 and α=(1+c)/2. Then αβ=−1 for β=(1−c)/2. Write γ=α². The ordinary Fibonacci values at even indices i=6a+h, h=2 or 4, satisfy c F_i = x−1/x with x=γ^(3a+h/2). For a squared index k=6b+j put y=γ^k. The second identity is 5 F_k²=y+1/y−2(−1)^j. Thus a fixed sum F_i+F_k² determines a constant s such that
```text
c(x−1/x) + y+1/y = s .
```
For an exact event of mode m=1 or 3 and support product D, γ has the applicable odd order mD. If choosing the other Binet root gives its inverse the same orders and coset sizes result. Each ordinary side is one coset of the subgroup of order D; a runs over it once. For the full joint bound in mode 3, the two ordinary cosets are disjoint and lie in the subgroup of order 3D. In mode 1 each side has D ordinary exponents. In each fixed complementary squared class, the free squared digits have product d dividing D. Their y values form one coset of order d without repetition, since the index increment is 6D/d and gcd(d,6)=1. Consequently each individual incidence is an actual torus point; in mode 3 this remains injective also across the two sides. Translating either coordinate by a nonzero constant reduces a coset to a subgroup.

## Absolute irreducibility, boundary and genus for every s

The equation is quadratic in y, with constant term 1 and discriminant (c(x−1/x)−s−2)(c(x−1/x)−s+2). The two factors have disjoint nonzero roots since p>2. The numerator of c(x−1/x)−t has two distinct roots unless t²=−4c². If both choices t=s±2 gave a double root, subtracting their square equations would give 8s=0. Then s=0 and c²=−1, which contradicts c²=5 for p>5. There is a simple root of the discriminant, so it is not a square in K(x). The curve is absolutely irreducible. Clearing xy gives five monomials, or four when s=0. An irreducible translate of a one-dimensional subtorus has a binomial Laurent equation. These curves therefore satisfy the nontoric hypothesis.

The two coordinate projections both have degree two. The quadratic cover of the x-line is separable. Its discriminant has at most four simple branch points in K*, and has a pole of even order two at both zero and infinity. The normalized compactification has genus at most one by Riemann–Hurwitz. The y-coordinate has neither a zero nor a pole over any finite nonzero x, by the monic quadratic equation and its constant term 1. There are at most four points above x=0 and x=∞ altogether. This gives Euler characteristic χ=2g−2+#boundary ≤4. Translation of torus coordinates preserves these facts. Singular torus points have preimages on the normalization.

## Explicit prime-by-prime bounds

For a coset product of sizes M and d, Corollary 2 gives an upper bound equal to the larger of the real cube root of 864 M d and 48 M d / p. Indeed the two bidegrees are 2, the Euler characteristic is at most 4, and cubing the coefficient in the first term gives 27·2·4·4. Both terms can be rounded down. The one-side bound uses M=D. For mode 3 use M=3D also for the two sides combined. For mode 1 twice the one-side bound covers the two sides. Take the minimum with each applicable older bound. All arithmetic in the verifier is integral, including the cube-root endpoints.

## Finite exceptional-prime screen

The Frobenius map on γ either fixes it or takes it to γ⁻¹. Hence an exact order n=mD divides p−1 or p+1. Since n and p are odd, p=2kn±1. Moreover n is odd and γ^n=1 implies L_n=αⁿ−α⁻ⁿ vanishes. For a chosen even multiplier B the screen checks every integer of the required form up to Bn by exact modular Fibonacci/Lucas arithmetic. A prime below the cutoff must appear among the divisors of L_n so obtained. A composite hit or a lower-order hit may be left in the exceptional count. The generic bound uses the conservative denominator Bn for every prime outside the list. Known incidence primes are removed from the exceptional list only on exact integer equality, and counted using their existing verified geometric regions. If some residual hits persist, charge up to their number at the original weaker bound separately for each mode. All other residual primes receive the uniform torsion-point caps. This proof applies to the local six-spoke incidence calculation. Kernel verification of the cited algebraic-geometry theorem and the unrestricted A154258 tail remain open in this work.
