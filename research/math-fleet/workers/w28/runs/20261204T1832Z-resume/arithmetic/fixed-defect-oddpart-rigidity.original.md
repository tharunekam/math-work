# A lower bound on the odd part of the totient at defect one

Paper result for Erdős problem 50 at the centre 3/4. Write φ for Euler's totient. Suppose that m is a positive integer satisfying

    4φ(m) − 3m = 1,       4φ(m) = 2^T z,       z odd.

The integer m is odd and squarefree. If z>1, set L=log₂ z. Then

    T ≤ 400 L⁴,       log₂(3m+1) ≤ 401 L⁴.                         (1)

In particular there are no nonpure solutions with z < 2^((log₂(3m+1)/401)^(1/4)). For every fixed 0<δ<1/4, all sufficiently large defect-one solutions have z>exp((log m)^δ). This excludes arbitrarily large nonpure solutions from a sector extending strictly beyond every polylogarithmic upper bound on z. It requires no bound on the rank, the largest prime factor, or the offset in a landing. It is an exclusion theorem, not an upper count of solutions in the surviving large-odd-part range.

## A congruence that lifts to an equality

The defining equation shows that gcd(m,φ(m))=1 and that m is odd. If p² divided m, then p would divide both m and φ(m), so m is squarefree. For each prime p|m write

    p−1 = 2^a h,       a≥1,       h odd,       H=log₂ h.

Because φ(m)=∏_(p|m)(p−1), one has ∑a=T−2 and ∏h=z. In particular a≤T−2 and 0≤H≤L. The congruences modulo p are

    2^T z ≡ 1,       2^a h ≡ −1.

Call p good in this proof if a>4(L+1)+2√(T H). Choose a nearest integer s to T/a, breaking ties either way, and put r=T−as. Then s≥1 and |r|≤a/2. Also s≤T/a+1/2, giving

    sH ≤ TH/a+H/2 < a/4+L/2.

Here TH/a<a/4 when H>0, and the strict displayed inequality also holds when H=0. If r≥0 the two congruences imply that p divides the integer

    (−1)^s 2^r z − h^s.

If r<0 they imply that p divides

    (−1)^s z − 2^(−r) h^s.

In the first case the two unsigned terms are at most 2^(a/2+L) and 2^(a/4+L/2). In the second they are at most 2^L and 2^(3a/4+L/2). Since a>4(L+1), in both cases the sum of the two bounds is strictly less than 2^a<p. Thus the corresponding integer vanishes. Both z and h are odd, so vanishing forces s even, r=0 and z=h^s. Every good prime therefore satisfies

    T=as,       z=h^s,       s even and positive.                   (2)

## The missing power of two

Assume z>1. Define the positive integer

    d=gcd(T, {v_ℓ(z) : ℓ prime, ℓ|z}),       V=(2^T z)^(1/d).

Then V is an even integer greater than 1. Since at least one ℓ divides z, d≤L. For every good prime, (2) gives s|d and p−1=V^(d/s). If d/s had an odd divisor e>1, the factorization X^e+1=(X+1)(X^(e−1)−X^(e−2)+⋯−X+1), at X=V^(d/(se))≥2, would contradict primality. Consequently d/s=2^i. As s is even, 0≤i<v₂(d). Each i gives at most one prime, and for that prime a=(T/d)2^i. Even if there are no good primes, their sum satisfies

    ∑_good a ≤ (T/d)(2^v₂(d)−1) ≤ T−T/d.                           (3)

In particular the term T/d cannot be supplied by this family of exact powers.

## Counting the remaining two-adic valuations

For each remaining prime with h>1, use a≤4(L+1)+2√(TH). There are at most L such primes, since ∑H=L and each of their H exceeds 1. Also ∑_(h>1)√H≤∑H=L. Their total a is at most 4L(L+1)+2√T L. Each remaining prime with h=1 has a≤4(L+1) and p=2^a+1. Primality forces a to be a power of two by the same odd-exponent factorization. Distinct such primes therefore contribute in total at most 8(L+1), by a geometric sum. Combining ∑a=T−2 with (3) gives

    T/d ≤ 2+4L(L+1)+2√T L+8(L+1) ≤ 26L²+2√T L,

using L≥1. Multiply by d≤L to obtain T≤26L³+2√T L². If √T>20L², the right side divided by T is less than 26/(400L)+2/20<1, impossible. This proves (1), since log₂(3m+1)=T+L and L≤L⁴.

## Endpoints and scope

When z=1, each factor p−1 of φ(m) is a power of two. The only solutions are the five pure Fermat prefixes m=1,5,85,21845,1431655765. An elementary derivation for this equation is as follows. With m=(2^T−1)/3 the congruence modulo 3 forces T even. All its prime divisors are 2^a+1 with a a power of two. The divisibility 2^a+1|2^T−1 gives 2a|T, because the order of 2 modulo the prime 2^a+1 is exactly 2a (it divides 2a and does not divide a, while 2a is a power of two). Here 3∤m because φ(m)/m>3/4, so a=1 is excluded. Put e=v₂(T). Summing all available a=2,4,…,2^(e−1) gives T−2≤2^e−2. Hence T=2^e, with every such a used. The prime candidate at a=32 is 2^32+1=641·6700417. Thus e≤5, and e=1,…,5 give the listed solutions since 5,17,257,65537 are prime. The z=1 solutions are already known from the reviewed Fermat-core work. The case z>1 and estimate (1) are the new result.

For the defect-one weight 1/log²(8φ(m)), estimate (1) and the five pure cases show that the whole subseries with z≤exp((log m)^δ), δ<1/4, has only finitely many terms. No summability statement for the remaining values of z, nor for other defects or all centres, follows. There are no analytic prime-distribution inputs. All uses of divisibility, prime factorization and finite sums are explicit above. This is a paper proof, without a Lean certificate.
