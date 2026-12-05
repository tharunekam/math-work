# Fermat primes in a three-prime support at defect one

Let m be positive with N=4φ(m)=3m+1. Let F≥5 be a Fermat prime divisor of N. Then the prime support of N cannot be {2,F}. If it is {2,F,r}, with r another odd prime, the following bounds hold.

* For every F≥5 one has r<2F+11.
* For F≥17 one has r<2F+7. If also r≡1 (mod 3), then r<F+5.

Both exponents on the odd primes can be arbitrarily large in this argument. For F=5 the separate finite certificate in this directory excludes every r. The proof uses the defining Fermat form F=1+2^(2^j), including for any as yet unknown Fermat prime.

## Lower bound on the Euler product

The integer m is odd. Its ratio ρ(m)=3/4+1/(4m) excludes 3 as a factor, and gcd(m,N)=1 excludes F. The integer N is 1 modulo 3, so r≠3. We have m>2 because F|N, and hence 8|N since φ(m) is even. Every p|m has p−1|φ(m). Write p−1=2^a F^e r^f with a≥1 and e,f≥0, omitting r in the pure case. Distinct prime divisors give distinct triples.

For e=f=0, any prime p is Fermat. Indeed an odd divisor of a greater than 1 would give a nontrivial factor of 2^a+1. The product of (1−1/p) over these factors is at least (3/4)F/(F−1). To verify the bound, include all Fermat numbers with j≥1 other than F, even when composite. Their reciprocal Euler factors are (1+2^(−2^j))^(−1). The product over all j≥1 equals 3/4 by the finite geometric telescoping identity. Removing F divides this product by (1−1/F). Including extra factors below 1 gives a lower bound.

For the terms with e≥1 and f=0, primality of 1+2^a F^e rules out divisibility by 3. Since F≡−1 (mod 3), a+e is even. Thus for odd e, a is odd, with sum of 2^(−a) equal to 2/3. For positive even e, its corresponding sum is 1/3. Replacing 1/p by 1/(p−1) and summing gives the upper bound

    L0=(2F+1)/(3(F²−1)).

For f≥1, whatever the value of F^e r^f modulo 3, at most one parity of a is possible. Its sum is at most 2/3. The extra reciprocal mass is therefore at most

    Lr=2F/[3(F−1)(r−1)].

If r≡1 (mod 3), the parity is determined solely by e. Including e=0 gives the sharper upper bound Lr'=F(F+2)/[3(F²−1)(r−1)]. These bounds include every possible extra prime. Set Lr=0 in the pure case. By the finite inequality ∏(1−u)≥1−Σu for u∈[0,1], the actual ratio satisfies

    ρ(m) ≥ (3/4)·[F/(F−1)]·(1−L0−Lr).

The surplus over 3/4 on the right is (3/4)·[F/(F−1)]·(1/F−L0−Lr). The exact equation and N≥8Fr require this last bracketed product to be at most 1/(8Fr−1). In the pure case replace r by 1 here and Lr by 0. The ensuing inequalities are all strict at the exclusion boundaries.

## Exact arithmetic at the boundaries

Write A(F,r)=F/(F−1)·(1/F−L0−Lr)−1/(8Fr−1). At fixed F, it increases with r because both subtracted terms decrease. In the pure case direct simplification gives

    F(5F²−6F−20)/[3(F−1)²(F+1)(8F−1)] > 0  (F≥5).

In the three-base case use the positive common denominator 3(F−1)²(F+1)(r−1)(8Fr−1). At r=2F+11 the numerator, in y=F−5, equals

    90y⁴+2048y³+15362y²+42420y+27800.

At r=2F+7 the numerator, in y=F−17, equals

    26y⁴+1676y³+39454y²+398312y+1431740.

In the case r≡1 (mod 3), replace Lr by Lr'. At r=F+5 the reduced numerator, in y=F−17, is

    5y⁴+315y³+7033y²+63813y+182274.

All denominators are positive. In each applicable range the displayed polynomial is positive, contradicting the necessary upper bound on the surplus. The attached program checks the rational functions and coefficients exactly.

## Finite consequence for the smaller odd prime

The earlier elementary large-base estimate bounds min(F,r)≤2^36. For completeness, if both odd bases exceeded 2^36, the total reciprocal mass outside the pure Fermat factors would be at most 2/2^36+1/2^72<2^(−34). The omission of the composite Fermat number 2^32+1=641·6700417 gives the pure factors ratio at least (3/4)(1+2^(−32)). Their product with (1−2^(−34)) exceeds 3/4+1/(4·2^36), whereas m≥min(F,r) follows from either base dividing φ(m). This is impossible.

When the smaller odd base is Fermat, its only possibilities up to 2^36 are therefore 5,17,257,65537. In combination with the bounds above, any such three-prime support has its larger base <131081. This is a finite restriction on the prime bases, across all exponents. It does not prove there is a solution on any of the remaining supports. The pointwise derivative problem remains open.
