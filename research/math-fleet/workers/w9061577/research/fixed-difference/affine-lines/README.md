# Exact local criterion on a primitive affine line of the first two indices

Write P(a)=a(a+1)(2a+1)/6 and f(x)=x³−x. Fix integers n,A,B,u,v with gcd(u,v)=1 (using absolute values for the gcd). The two indices on the line are a=A+uk and b=B+vk, with k integral. Their common parameter is preserved in the congruence statements below. Put D=gcd(u+v,A+B+1), taken nonnegative.

**Theorem.** There are p-adic integral solutions at every prime (with the odd-coordinate convention at 2), or equivalently solutions of P(A+uk)+P(B+vk)+P(c)≡n modulo every positive integer, precisely when X³−X≡24n has a root modulo every prime dividing D. If D>0, this is equivalent to a single root modulo D. The real equation has a point by fixing k and solving an odd-degree polynomial. For D=0 the first two odd coordinates always cancel; the prime-divisor condition is then imposed at every prime.

The criterion specializes to D=|j| on a fixed midpoint by taking A=0, u=1, v=−1, B=j−1. It imposes no restriction for fixed differences u=v=1 since D divides two. For an arbitrary integer-slope graph b=sa+t, the only possible obstructing primes divide gcd(s+1,t+1). For example, the non-canceling line b=4a+4 makes every target on it satisfy f(z)≡24n mod 5. It is therefore impossible for n=8782. By contrast b=4a+3 has D=1 and is soluble at all places for every target.

## Finite field argument

Let p>3 and write X=2(A+uk)+1, Y=2(B+vk)+1. At least one of u,v is nonzero modulo p by primitivity; swap X,Y if needed to make X a coordinate on the line. Then Y=λX+d in F_p, and the sum in the first two coordinates equals

    (1+λ³)X³+3λ²d X²+(3λd²−1−λ)X+d³−d.

The three nonconstant coefficients vanish exactly at λ=−1, d=0. Indeed λ³=−1 makes λ nonzero, so the quadratic coefficient forces d=0, and the linear coefficient then gives λ=−1. This cancellation is equivalent to u+v≡A+B+1≡0. It gives f(X)+f(Y)=0 and makes a root of f(z)≡24n necessary.

For all other lines, f(z) plus this nonconstant polynomial g(X) of degree at most three attains every residue. For cubic g, a translation removes its quadratic coefficient since p>3; its image cardinal is odd because an odd cubic's image is symmetric under negation and contains zero. Also 3|im g|≥p. The same parity holds for S=im f, and 3|S|≥2p−1 by the collision conic of f. Thus |S|+|im g|≥p. As a sum of two odd integers it strictly exceeds odd p, proving an intersection with every translate. For a quadratic g, its image has (p+1)/2 elements and |S|>(p−1)/2. A nonconstant linear g is surjective.

Every point so obtained can be made simple in z: if 3z²=1, replace z by −2z, which retains f(z) and has derivative 3. Thus one can keep a single integer representative of k fixed while lifting z to all powers of p. In the cancellation case a root of f(z)≡24n is equally sufficient, because one may fix k=0 and apply the same simple-preimage argument to 24n−f(2A+1)−f(2B+1).

## Small primes, arbitrary moduli and fixed offsets

At p=2 or 3 put k=0 and n′=n−P(A)−P(B), an integer. At 2 the identity f(1+4w)=8(w+6w²+8w³) shows f(z)=24n′ has an odd 2-adic solution. At 3 use z=0 mod 3 and its unit derivative. To obtain one solution of a prescribed original modulus m, solve at all divisors of 24m; combine k,z by the Chinese remainder theorem. The lift at 2 fixes z odd, so c=(z−1)/2 is integral. The odd-coordinate numerator condition modulo 24m is exactly the original sum modulo m. Conversely, solutions of every original modulus yield the required first-order divisibility in the cancellation case. For D>0 the roots of f(z)=24n at its prime divisors lift to their powers by the same argument (at 2 and 3 use the two small-prime charts), and combine to a root modulo D.

## Arbitrary directions

For arbitrary integers u,v, drop primitivity and put M=gcd(u,v), D=gcd(u+v,A+B+1). The full classification asks for roots of f(z)≡24[n−P(A)−P(B)] at primes dividing M, as well as roots of f(z)≡24n at primes dividing D. If p divides both slopes, the first two indices are fixed modulo p, giving precisely the first condition and its parametric lift by fixing k=0. If at least one slope is nonzero the preceding line classification applies. At primes dividing both M and D, A+B+1 vanishes, and the shifted target agrees with 24n modulo p. Both conditions are unconditionally satisfied at 2 and 3. For positive M,D these two root conditions can each be evaluated at their entire modulus by simple-root lifting and CRT. When either gcd is zero its primes comprise all primes, so the divisibility formulation continues to hold.

These are exact statements about local solvability. They explain the limits of sieves based on the original affine equations. Global integral points can still be excluded on locally admissible lines by the separate descent arguments, as the signed midpoint and fixed-difference examples demonstrate.

The verified research modules for the midpoint special case are under `research/fixed-sum-descent/local-criterion`; the fixed-difference field modules are under `research/fixed-difference/local-criterion`. `AffineField.lean` gives the general local field rule. The accompanying small-prime program exhausts all normalized affine lines Y=λX+d and all targets for each p in its range. The proof above covers arbitrary primes and offsets.
