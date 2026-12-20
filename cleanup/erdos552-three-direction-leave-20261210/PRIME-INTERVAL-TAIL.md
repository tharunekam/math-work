# Exact prime-power interval tails and a limitation of the construction

Generation 32; scoped support for W9061569/W103. Classical affine polarity attribution retained. This is a consequence of the two earlier mathematical interval constructions, not a new independently verified registered root.

For even k>=4 put a=k+1. The prior constructions give all integer orders in
* [a q,q^2] for every odd prime power q>=k+3 (UNRESTRICTED-FIBER-INTERVAL.md);
* [k q,q^2] for every power of two q>=k+2 (CHAR2-INTERNAL-MATCHING-INTERVAL.md).
Disjoint unions of k-regular C4-free graphs are again k-regular and C4-free. The conclusions below are conditional on those written graph constructions, which still need complete Lean assembly and independent owner review.

## An unconditional asymptotic consequence in written mathematics

For every real epsilon>0 and every sufficiently large even k, every integer
N>=k^2+(2+epsilon)k^(61/40)
is attainable. The exponent 61/40=1.525 comes from Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*, Proc. LMS 83 (2001), 532–562, Theorem 1, DOI 10.1112/plms/83.3.532 (https://doi.org/10.1112/plms/83.3.532). That theorem gives a prime in [y-y^theta,y] for all sufficiently large real y, theta=0.525.

Fix eta>0 and a=k+1. If s=sqrt(N)>=a+(1+eta)a^theta, set y=s^2/a. We have
y-y^theta>=s iff s-a>=a^(1-theta)s^(2theta-1).
The ratio on the left to the right is increasing in s>=a: after dividing both sides by s the left side is 1-a/s, increasing, and the right side is a^(1-theta)s^(2theta-2), decreasing. At s=a+(1+eta)a^theta the ratio tends to 1+eta as a grows. Hence for all sufficiently large a, the BHP prime q satisfies s<=q<=y. It is odd and q>=a+2 since s-a tends to infinity. Therefore aq<=N<=q^2. Finally (a+(1+eta)a^theta)^2=k^2+(2+2eta+o(1))k^(1+theta); take eta<epsilon/2. This uses a published prime-gap result, not an explicit numerical BHP cutoff or a claim of novelty against the literature. In particular it does not settle the constant-offset two-square band.

## Exact finite tail of this particular family

For fixed k, call the displayed integer intervals generators. If a generator [L,U] satisfies U>=2L, repeated disjoint unions fill every integer >=L (as in the earlier argument). For odd primes p,p+d, their intervals join without a hole exactly when a(p+d)<=p^2+1. If p>=a+G and d<=G, then
a(p+d)<=a(p+G)<=p(a+G)<=p^2.
Thus any chain of such primes with gaps <=G joins. Up to sieve bound B=4(100000+2), the exact maximum gap between consecutive odd primes is 112. Start at the first prime >=a+112 or the first prime >=2a, whichever is smaller. The chain to the first prime >=2a gives a complete integer tail from a times the starting prime. A power of two q0>=2k gives another complete tail from k q0. The first of these seeds is enough.

Merge all generators with lower endpoint below the seed backwards in decreasing lower-endpoint order. Whenever the upper endpoint plus one reaches the current tail, extend the tail to that lower endpoint. All other intervals may be discarded for this calculation: either their upper endpoint remains below the final tail, or they subsequently lie entirely below/inside the connected component found by the sweep. Equivalently, the connected component containing the infinite tail in the union of integer intervals determines its exact left endpoint T. The independent forward implementation merges every odd prime-power and power-of-two interval in increasing lower-endpoint order until reaching a generator with U>=2L. The finite sieve includes such a generator by the power-of-two bound q0<4k (or q0=2k), and all generators with lower endpoint below the seeds are in the sieve, since even the smallest lower endpoint at a field q is kq.

Let Lmin be the first generator's lower endpoint. Both programs check T<=2Lmin at every tested degree. T-1 is not in the union of individual generator intervals by the connected-component construction, and T-1<2Lmin excludes a disjoint union with two or more components. Hence T is the exact least integer such that every larger integer is attainable *by these generators and their disjoint unions*. This is not an obstruction to other regular C4-free graphs.

The exact regression through 100000 even degrees (4<=k<=100000, 49999 degrees) found a largest integer offset c=71 required by this tail guarantee, where c is the least nonnegative integer satisfying (k+c+1)^2>=T. The worst degree is 31326, T=985829363; 17455 degrees have T=Lmin. The maxima of c through k=100,1000,10000,100000 respectively are 7,19,35,71. The forward and backward sweeps agree on T and Lmin for all 49999 degrees, with checksum d796b4a5. A separate sieve marks prime powers by repeated powers of enumerated primes rather than the smallest-prime-factor sieve; its aggregate agrees and its full-seed replay agrees on the first 4999 degrees. The 32-bit checksum is a regression aid only, not cryptographic evidence. Exact integer arithmetic stays below 2^53 in both programs.

## Infinitely many degrees that this method cannot cover

For each fixed integer c>=0, there are arbitrarily large even degrees k for which **no order** in [(k+c+1)^2,(k+c+3)^2) is obtained by the displayed generators, even allowing disjoint unions.

Indeed if a generator at field q covers N in the band, then kq<=N<=q^2. Consequently q>=k+c+1; also q<N/k+1 and more precisely q<=N/k<(k+c+3)^2/k=k+2c+6+(c+3)^2/k. If k>(c+3)^2 this forces q<=k+2c+6. Choose for each integer i in [c+1,2c+6] a pair of distinct odd primes, all these primes mutually distinct. By the Chinese remainder theorem there are arbitrarily large integers k simultaneously congruent to 0 modulo 2 and to -i modulo the two primes assigned to i. Choose k large enough that k+i is divisible by both primes and is positive. Each candidate q=k+i therefore has at least two distinct prime divisors and is not a prime power. None of the generators can cover the band. Every component made by a generator has order >=k(k+2); for large k the band upper endpoint is less than 2k(k+2) (for example require both 2(c+3)<=k and (c+3)^2<=k). Hence using two or more such components cannot help.

This pinpoints a genuine limitation of the interval method and gives a family of arithmetic test degrees for alternative constructions. It does NOT establish missing graph orders, prove H2, or refute H2. In particular it does not say that a prime-free interval forces the absence of a regular C4-free graph. No upstream filing is eligible from this result alone.

## Verification and reproduction

Run node prime_interval_tail_audit.mjs and node prime_interval_tail_independent.mjs, comparing each output to its corresponding committed JSON. Both were executed as exact JS functions before their identical sources and print wrappers were written. PrimeIntervalTail.lean formalizes interval joining, the prime-gap bridge, the necessary candidate-field window, exclusion of two components in the band, and absence of any candidate generator under an abstract field-order exclusion. Its pinned native workflow is separate from the written graph theorem and the BHP/CRT reasoning.
