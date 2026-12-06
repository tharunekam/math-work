# A factor-free reduced exponent for arbitrary quartic candidates

For k≥1 put u=k⁴ and N=u+1. The following computation requires the prime-power factorization of k. For every prime power g=ℓ^j with ℓ^a exactly dividing k and 1≤j≤4a, put L=lcm(8,g) if k is even, and L=g otherwise. In either case L divides u. Let s be the least strictly positive residue of u/L modulo L (using L for the zero residue). Retain g only if

    (L+1)² ≤ N,           L²(s−1)+Ls ≤ u.

Take E(k) to be the product, over primes ℓ dividing k, of the largest retained power of ℓ, using 1 for an empty set. Then, for every composite N and every nonnegative integer base b,

    bᵘ ≡ 1 (mod N)    if and only if    bᴱ⁽ᵏ⁾ ≡ 1 (mod N).

To see the integer restriction, suppose L divides d−1 for a proper divisor d>1 of N. Since L divides N−1, L divides N/d−1. Write the factors 1+LA and 1+LB with A,B positive. Their product proves the square bound. The identity u/L=A+B+LAB shows that A+B≥s; positivity gives AB≥A+B−1≥s−1. This proves the other bound. If k is even, every prime factor p of N is odd and k has order eight modulo p, since k⁴≡−1. Hence p≡1 mod 8. For any p dividing composite N, each prime power g dividing gcd(u,p−1) satisfies both integer tests by taking d=p. Thus gcd(u,p−1) divides E(k). This is a simultaneous bound on the whole possible exponent without a factorization of N.

If bᵘ≡1, b is a unit modulo N. For p^t exactly dividing N, its order divides u and is prime to p since (u,N)=1. The kernel of reduction of units modulo p^t to units modulo p has p-power order, including p=2. Consequently the order equals its reduction modulo p and divides gcd(u,p−1), hence divides E(k). This works for every prime power of N. Conversely E(k) divides u. For odd k>1, N is even and greater than two, so this single exponent test already decides the full base-three condition including compositeness.

There is also a single test for all even k=2^a v with odd v≤2^a and 3∤k. For g=2^{4a} the square test fails: u=2^{4a}v⁴≤2^{8a} and (g+1)²>u+1. Hence v₂(E(k))<4a. If N were prime it would be 5 modulo 12; quadratic reciprocity makes 3 a quadratic nonresidue modulo N. Its order therefore has full two-part 2^{4a}. Thus 3ᴱ⁽ᵏ⁾≡1 (mod N) in this sector is equivalent to composite base-three Fermat pseudoprimality.

A further bound holds uniformly in the exponent when k=vℓ^a with (v,ℓ)=1 and prime ℓ>v⁴. Every proper divisor d of N has v_ℓ(d−1)≤⌊4a/3⌋. Otherwise select g=ℓ^j with j=⌊4a/3⌋+1≤2a. Then g² divides u, and the integer restriction at L=g has s=g, so u≥g³. But ℓ^{3j−4a}≥ℓ>v⁴, contradicting u=v⁴ℓ^{4a}. Thus the corresponding component of every passing order divides ℓ^⌊⁴ᵃ/³⌋, uniformly for every positive a. For v=1 this agrees with the sharp earlier cube bound.

Run `node general-exponent.js`. The independent checker factors every N through k=600, tests the exponent bound on all 1,472 distinct prime factors across the 525 composite values, and compares the complete and shortened modular tests at 23 separate bases per composite. The factor-free calculation itself can eliminate exponents even when a primality test or factorization of N would be expensive. This criterion supplies candidate screening for the existential problem and gives no positive witness by itself.
