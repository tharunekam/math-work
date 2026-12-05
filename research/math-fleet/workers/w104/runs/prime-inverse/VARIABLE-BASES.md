# A quantitative obstruction with varying base and torus exponents

Let p≥127 be an odd prime, Q=2ᵖ, M=Q+1 and L=M/3. In ambient degree 2p there are at least

    Q^(3/4)/(32768√p)

distinct nonfixed reciprocal pairs of Frobenius orbits with at least 6p+4 inputs at differential output one. Representatives for the first member of each pair can be chosen with base and signed torus residues (−t,±r). Their signed torus heights exceed (2p√Q)^(1/3). Their ambient binary Hamming weights are at least (p+1)/2. The representatives use at least T/5 different base Frobenius orbits, with T=⌊√Q/(1024p)⌋. This theorem counts excluded pairs regardless of the differential spectrum of the smaller base field.

## Primitive pairs on a family of curves

Take any odd 1<t≤T coprime to Q²−1. On the circle use the equation

    (u+u⁻¹)ᵗ(v+v⁻¹)=1.                                      (1)

Whenever u,v both generate the index-three circle subgroup, lift the slope v=uʳ uniquely to a unit r modulo M with r≡1 modulo 3. Combine r and −t by the Chinese remainder theorem. The trace-one input x=1/(1+u) gives output one by the squared real-output formula. It has degree 2p, and the Frobenius and Möbius orbits give at least 6p+4 inputs as in the [inverse-base theorem](PRIME-HALF-DEGREES.md).

On the geometric curve Cₜ of (1), putting z=1/(v+1) gives the Artin–Schreier equation z²+z=(u+u⁻¹)ᵗ. The right side has exactly two poles, both of odd order t. It cannot be an Artin–Schreier difference, so the curve is geometrically integral. The local different exponent at each pole is t+1. Riemann–Hurwitz gives genus t. The zero and pole divisors of u each have degree two and are supported at one point each. At u=1 the right side has a zero of order 2t. The two unramified branches z=0 and z=1 give the unique pole and zero of v, respectively of order 2t each. The four supports are distinct. [Artin–Schreier ramification, Stichtenoth, Algebraic Function Fields and Codes, Proposition 3.7.8](https://doi.org/10.1007/978-3-540-76878-4).

For odd positive α,β dividing M with gcd(β,t)=1, adjoin xᵅ=u and yᵝ=v. The first extension has degree α because the valuation of u at its zero is two. At the zero of v, u=1 is a unit and the first geometric cover splits completely. The order 2t of v is consequently unchanged and coprime to β, so the second extension has degree β. There are two branch points of index α from u, and two of index β from v, omitting index one where applicable. Tame Riemann–Hurwitz gives

    g_(α,β)=1+αβ(t+1)−α−β.

Take the norm-one torus form using the Möbius parametrization in the inverse-base proof. No rational points occur above the four geometric boundary divisors. Every (u,v) in the image of the two power maps has exactly αβ rational lifts. The number N_(α,β) of ordered pairs satisfying (1) with those image conditions thus satisfies

    |N_(α,β)−(Q+1)/(αβ)| ≤ 2g_(α,β)√Q/(αβ) ≤ 4t√Q.

This holds for the covers (3,3), (3ℓ,3) and (3,3ℓ) for every prime ℓ dividing L, since t is coprime to M.

Write ν for the number of distinct prime divisors of L and ε for the sum of their reciprocals. To sieve for generators, start with N_(3,3) and subtract N_(3ℓ,3) and N_(3,3ℓ) for each ℓ. Every pair failing the generator condition is subtracted at least once. The number of generating pairs is at least

    (Q+1)(1−2ε)/9 − 4t(1+2ν)√Q.

All prime divisors of Q²−1 other than 3 are 1 modulo 2p. For Q−1 their order of 2 is p and they are odd, while for L that order is 2p. There are at most 2p such primes. The sum of their reciprocals is at most (1+log(2p))/(2p)<1/32 at p≥127 by ordering the primes. Since ν≤p and t≤√Q/(1024p), the error term is at most 12Q/1024. Every eligible t therefore gives at least Q/12 generating pairs.

## Extracting different orbits of large height

For one slope take |a|≤⌈√(tL)⌉ and |b|≤⌈√(L/t)⌉, not both zero, with a+rb≡0 modulo L. A rectangle of residues i+rj supplies the relation by pigeonhole. The degree of the pole divisor of uᵃvᵇ on Cₜ is 2|a|+2t|b|, since the four supports are disjoint. This bounds the number of generating points for each slope by 8√(tQ). If its full signed reduced height is at most H=⌊(Q/(512t))^(1/3)⌋, its own relation bounds this degree by 2(1+t)H. There are at most 2H² such slopes. Deleting them costs at most 8tH³≤Q/64 incidences. Thus at least √(Q/t)/128 distinct oriented slopes remain at each eligible t. Their height exceeds (Q/(512t))^(1/3)≥(2p√Q)^(1/3).

Different odd t in this range give distinct base Frobenius orbits. If 2ʲt≡t′ modulo Q−1 with 1≤j≤(p−1)/2, the product is less than Q−1 and even, whereas t′ is odd. For larger shifts use the inverse rotation on t′. Rotations preserving one base give just the two signed torus slopes, and r≡1 modulo 3 selects one orientation. If one of the selected orbits were reciprocal to another, including itself, then tt′≡2ʲ modulo Q−1 for some 0≤j<p. Since tt′<Q−1 and is odd, this forces tt′=1. Here t,t′>1.

Among 1≤t≤T, at least T/3−2 are odd and prime to 3. Excluding the other primes dividing Q²−1 removes at most T/32. For p≥127 one has T≥40, leaving at least T/5 eligible t>1. Summation gives at least √(QT)/640 separate reciprocal pairs. With T≥√Q/(2048p) this exceeds the claimed lower bound. Finally −t modulo Q−1 is the p-bit complement of t. Since t<2^((p−1)/2), that residue has at least (p+1)/2 ones. Reducing an ambient exponent modulo Q−1 by grouping bit indices modulo p and performing cyclic carries cannot increase its weight.

The [finite-field checker](variable-base-check.mjs) reconstructs primitive circle pairs in five different negative bases and independently evaluates all 70 projective-orbit inputs for each resulting degree-22 exponent. Its [results](variable-base-output.jsonl) check the construction below the uniform analytic range. The [fixed-base theorem](PRIME-HALF-DEGREES.md) has a stronger height estimate in the particular base −1 and works for every prime p≥7.
