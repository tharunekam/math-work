# Counting terminal exponents in a free prime-power component

Use [the root-tree notation](PRIME-POWER-ROOTS.md) for a free component C=(X^q+1)/(X+1), X=2^L and L=2^t q^(j−1). Write z for its number of terminals, r for its number of root primes, and K=L(q−1). If L≥17, then

    1.25506 K > zL + z(z+1) log(L)/2.

Every root tree has a terminal, so r≤z. As C>X^(q−2), the largest root prime P satisfies P>X^((q−2)/z). In particular for L=2q the largest root exceeds X raised to a power of order at least √log(q) as q tends to infinity. This strengthens the pointwise factor-size bound for the first repeated level.

## Distinct terminal exponents

Every ordinary vertex is larger than X. At a terminal v, the positive integer v+1 has no odd prime factor, hence v=2^u−1 with u>L and u prime. Distinct terminal vertices give distinct exponents. Each contributes exactly u to the total K=∑ v₂(w+1) for all ordinary vertices of this part. In increasing order u₁<⋯<u_z, therefore ∑u_i≤K.

We use the bounds π(y)>y/log y for y≥17 and π(y)<c y/log y for y>1, with c=1.25506. Then π(u_i)≥π(L)+i and log(u_i)>log L imply c u_i>L+i log L. Summation proves the claim. Without either prime-count estimate one may use zL+z²≤K when L is even: the smallest possible distinct odd prime exponents above L are at least L+1,L+3,…,L+2z−1. The logarithmic bound uses [Rosser and Schoenfeld (1962), Corollary 1, equations (3.5)–(3.6)](https://doi.org/10.1215/ijm/1255631807).

## A consequence for arbitrary repeated odd primes

Suppose now that v₂(n)=2m with m odd. Let R be the sum of the exponents of all repeated odd prime factors of n. If Ω(m)>R+1, then n has an odd prime factor greater than 2^500000000000, and v₂(n)≥2·10^22.

The [exhaustive divisor certificate](HUNDRED-BILLION-CUTOFF.md) supplies a free component with q≥11, k=j−1 odd, s=q^k, L=2s, s≥T=10^11 and qs≥T². If k≥3, then q≤s^(1/3) gives s≥T^(3/2). Since T^(3/2)>(5/2)T, any of the compulsory primes exceeding 2^(2s) suffices.

Otherwise k=1, so q=s≥T, L=2q and K=2q(q−1). If z≥2(q−2)/5, then z>39q/100. We have log L>24; for instance e<11/4 and (11/4)^24<2·10^11. The right side of the terminal inequality would exceed

    (78/100 + 12·(39/100)^2) q² = 2.6052 q².

Its left side is less than 2.52q². This contradiction gives z<2(q−2)/5. Consequently P>X^(5/2)=2^(5q)≥2^(5T). The bound on v₂(n) comes from q^(k+1)|m. This conclusion is conditional on the specified multiplicity inequality. Its analytic input is the cited prime-count estimate and its finite input is the complete proper-factor table.

## Further root constraints

For a root p_i=2^(L+h_i)−b_i set α_i=b_i/2^h_i. Since the root weights multiply to W<1+1/X and the i-th root tree has weight (1−α_i/X)^−1, expanding the product gives ∑α_i<1. In particular ∑2^(−h_i)<1, whereas ∑h_i=L(q−1−r) by the total exponent identity. AM–GM yields (2^((L(q−1−r))/r))>r. This is independent of the root bound obtained by counting terminal primes.

In the L=2q^(j−1), q≥11 case, every root has ord_p(4)=2q^j as proved in the root note. The order of 2 is then 4q^j, so p≡1 mod 4q^j. At each common degree h, distinct root offsets b_i are positive, are 3 modulo 4, and differ by a multiple of 4q^j. If r_h roots have that degree, their sum of offsets is at least 3r_h+2q^j r_h(r_h−1). The preceding inequality consequently requires

    ∑_h [3r_h+2q^j r_h(r_h−1)] / 2^h < 1.

Every individual root in this same branch also satisfies 2^h>q. Put A=2^h. The congruences X≡4 mod q and p≡1 mod q give q|4A−b−1. Since b≡3 mod 4 and q is odd, 4q also divides this integer. It is positive and strictly less than 4A. Equivalently the narrow interval [3A/4,A−1] must contain a positive multiple of q. This strengthens the homogeneous root-height estimate when j=2 and q is large.

These are restrictions on the possible factorizations of a free prime-power component. The complete graph argument and the analytic bound above have written proofs and are awaiting formalization.
