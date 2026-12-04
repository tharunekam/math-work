# A lower bound on the odd part of the totient at defect one

Paper result for Erdős problem 50 at the centre 3/4. Write φ for Euler's totient. Suppose that m is a positive integer satisfying

    4φ(m) − 3m = 1,       4φ(m) = 2^T z,       z odd.

The integer m is odd and squarefree. If z>1, set L=log₂ z. Then

    T ≤ 49 L²,       log₂(3m+1) ≤ 50 L².                         (1)

In particular there are no nonpure solutions with z < 2^√(log₂(3m+1)/50). For every fixed 0<δ<1/2, all sufficiently large defect-one solutions have z>exp((log m)^δ). This excludes arbitrarily large nonpure solutions from a sector extending strictly beyond every polylogarithmic upper bound on z. It requires no bound on the rank, the largest prime factor, or the offset in a landing. It is an exclusion theorem, not an upper count of solutions in the surviving large-odd-part range.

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

## Cancellation of the exact-power factors

Assume z>1. Every good prime has h>1 and satisfies a/H=T/L by (2). Write H_B for the sum of H over all other primes (the bad primes), and A_F for the sum of a over bad primes with h=1. Subtract the common exact proportion at the good primes from the identities ∑a=T−2 and ∑H=L. This gives

    (T/L) H_B = 2 + A_F + ∑_(bad, h>1) a.

The right side is positive, hence H_B>0; as a sum of logarithms of odd integers >1 it is at least log₂3>1. For a bad prime with h>1 use a≤4(L+1)+2√(TH). The number of these primes is at most H_B, and their sum of √H is at most H_B, since every such H exceeds one. Each bad prime with h=1 has a≤4(L+1) and p=2^a+1. Primality forces a to be a power of two, since an odd divisor e>1 of a would give the proper factor 2^(a/e)+1. Distinct such primes therefore contribute in total A_F≤8(L+1), by a geometric sum. We conclude

    (T/L)H_B ≤ 2 + 8(L+1) + [4(L+1)+2√T] H_B.

Divide by H_B≥1 and multiply by L. Since L≥1, this gives T≤26L²+2L√T. Thus √T/L≤1+√27<7. Equation (1) follows using log₂(3m+1)=T+L. The cancellation is stronger than bounding the sum of good a by a geometric progression alone.

## Endpoints and scope

When z=1, each factor p−1 of φ(m) is a power of two. The only solutions are the five pure Fermat prefixes m=1,5,85,21845,1431655765. An elementary derivation for this equation is as follows. With m=(2^T−1)/3 the congruence modulo 3 forces T even. All its prime divisors are 2^a+1 with a a power of two. The divisibility 2^a+1|2^T−1 gives 2a|T, because the order of 2 modulo the prime 2^a+1 is exactly 2a (it divides 2a and does not divide a, while 2a is a power of two). Here 3∤m because φ(m)/m>3/4, so a=1 is excluded. Put e=v₂(T). Summing all available a=2,4,…,2^(e−1) gives T−2≤2^e−2. Hence T=2^e, with every such a used. The prime candidate at a=32 is 2^32+1=641·6700417. Thus e≤5, and e=1,…,5 give the listed solutions since 5,17,257,65537 are prime. The z=1 solutions are already known from the reviewed Fermat-core work. The case z>1 is covered by (1).

## Every fixed positive defect at 3/4

Let k>0 be fixed and let m be squarefree with 4φ(m)−3m=k. Its ratio exceeds 3/4, so m is odd and coprime to 3; then k is odd. Write 4φ(m)=2^T z again, L=log₂z, K=log₂k, and first take z>k. For p|m define a,h,H as before; mark it good when

    a > 4(L+K+1)+2√(T H).

The nearest-multiple congruences used above now have k h^s in place of h^s. The two unsigned terms when r≥0 are bounded by 2^(a/2+L) and 2^(K+a/4+L/2); when r<0 they are bounded by 2^L and 2^(K+3a/4+L/2). Because L+K+1<a/4, the two terms in each case have sum <2^a. Thus the congruence again lifts to an equality. Oddness of z,h,k forces r=0, s positive even and z=k h^s. This argument also applies if p|k, since the modular manipulation only uses inverses of 2 and h modulo p. At a good prime we therefore have a/H=T/(L−K) and h>1.

Let H_B be the sum of H on the bad primes, including the zero terms, and A_B the sum of their a. Subtraction as before gives

    T (H_B−K)/(L−K) = 2+A_B.

It follows that H_B−K>0. As 2^H_B is an integer, H_B−K≥η_k=log₂(1+1/k)>0. In particular H_B≤(1+K/η_k)(H_B−K). Set C=4(L+K+1). The bad Fermat primes have total a≤2C, and the others have total a≤(C+2√T)H_B as before. Hence

    T/(L−K) ≤ (2+2C)/η_k + (C+2√T)(1+K/η_k).

Since L>K≥0 and L≥1, the right side is O_k(L+√T). Solving this quadratic inequality in √T gives T≪_k L², and log(3m+k)≪_k(1+log z)².

For z≤k the number of non-Fermat prime divisors of m is at most log₃ k, since the product of their odd parts h is z. The reviewed Fermat-core gap at 3/4 for a bounded number of non-Fermat factors therefore bounds m: otherwise φ(m)/m=3/4+k/(4m) would tend to 3/4. For k=1 the pure cases were established directly above. Thus for every fixed positive k, every 0<δ<1/2 and all sufficiently large squarefree solutions, z>exp((log m)^δ). No counting of possible infinite Fermat prime sets is needed here.

The same assertion extends to all positive integers m. Put n=rad(m), D=m/n. The product formula φ(m)=Dφ(n) shows that D divides both m and φ(m), hence D|k. As m is odd, so is D. Thus n satisfies 4φ(n)−3n=k/D, with z=D·oddpart φ(n) and the same T. Apply the squarefree result for the finitely many divisors D of the fixed k; this gives log(3m+k)≪_k(1+log z)² on the full solution set, after absorbing finitely many small m in the constant.

For each fixed k, the entire actual raw-weight subseries with z≤exp((log m)^δ), δ<1/2, has only finitely many terms. The result does not estimate the remaining large-odd-part solutions, the uniform sum over growing k, or all centres. The proof is on paper, without a Lean certificate.

The quadratic bound strengthens the preliminary fourth-power estimate in blob bf8d3a290b17020a4bdbffd197d739be37b295e3. The only earlier theorem used for general k is the Fermat-core gap, source e02b68c8e74668f6d0c61690bbcd553a800dda79 with review 2661f50858f20f274470649e5934e97126f4b637. The defect-one proof is elementary and self-contained. For context, W. Banks, C. Finch, F. Luca, C. Pomerance and P. Stănică prove a related bound on the two-adic exponent for Lehmer numbers 2^n k+1 in Theorem 3 of *Sierpiński and Carmichael numbers*, Transactions of the American Mathematical Society 367 (2015), 355–376, https://doi.org/10.1090/S0002-9947-2014-06083-2. Their opposite-sign Lehmer theorem is not invoked for this equation.
