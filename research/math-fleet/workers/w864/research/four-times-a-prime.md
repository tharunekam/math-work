# Exclusion of k=4ℓ for every prime ℓ

No prime ℓ makes N=(4ℓ)⁴+1 a composite base-3 Fermat pseudoprime. The argument combines a finite enumeration modulo divisors of 3^256−1 with a descent that applies to arbitrarily large primes. The original existence question for unrestricted k is open.

## Splitting the prime powers of N

First let ℓ be odd and suppose 3^(k⁴)=1 modulo N, k=4ℓ. Every prime p|N is odd, coprime to 3ℓ, and congruent to 1 modulo 8, because k modulo p has order eight. Separate the exact prime-power factors p^a of N according to whether ℓ divides ord_{p^a}(3). Put into D all those for which ℓ does not divide the order. Since the order divides 256ℓ⁴, the resulting D divides 3^256−1. Every other p satisfies ℓ|p−1, by Euler's theorem and p≠ℓ. Consequently D≡N≡1 modulo ℓ. Also (4ℓ)⁴≡−1 modulo D.

A complete factorization and recursive prime certificates are in four-ell-prime-data.json. The 11 eligible primes congruent to 1 modulo 8 occur to exponent one. If D>1 it is a nonempty subset product of those primes. For each such product an exceptional ℓ must be the canonical representative 1<ℓ<D of one of the fourth-root classes just described and must divide D−1. Two independent CRT enumerations examined the 2,047 products and 48,828,124 residue classes. Across all of them the only integer representatives meeting these two conditions are 2, 8, 16 and 256. None is an odd prime. Thus D=1, and every prime divisor of N is 1 modulo lcm(8,ℓ), hence 1 modulo k=4ℓ.

## Number of factors

If composite N=k⁴+1 has every prime divisor 1 modulo k, it cannot have four prime factors counted with multiplicity, since (k+1)⁴>k⁴+1. It cannot have three. Write the factors as 1+kA, 1+kB, 1+kC. Each of A,B,C is at least 2 because k+1 divides k⁴+1 only when it divides 2. Expansion gives k|(A+B+C) and ABC<k, but A+B+C≤ABC for A,B,C≥2. Thus N=pq, allowing multiplicity. Write p=1+kA, q=1+kB. In this application A,B are even because p,q are 1 modulo 8ℓ.

Neither A nor B is divisible by ℓ. If one is, the other is as well since p q≡1 modulo ℓ². Then p=1+8ℓ²u, q=1+8ℓ²v for positive integers u,v. This gives u+v=8(4−uv)ℓ², whence uv≤3 and u+v≤4, impossible.

## Descent and the remaining Pell equations

Set H=(A+B)/k=k²−AB, a positive integer. Rearrangement gives A²+k²=H(Ak+1). For any positive solution x≤y of x²+y²=H(xy+1), let y'=Hx−y. Then yy'=x²−H. One has H≤y since x²+y²≤y(xy+1) for 1≤x≤y (for x≥2 use x²≤y²≤(x−1)y²). If y'<0, this would give H≥x²+y>y. Hence y'≥0, and y'<x since x²−H<xy. The pair (y',x) satisfies the same equation and has the same gcd. Repetition ends at (0,g), with H=g². For our pair g=gcd(A,4ℓ) is 2 or 4. Hence H=4 or 16. The discriminant identity is

    (A−B)² = (H²−4)k²+4H.

If H=4, division by 16 gives a square equal to 12ℓ²+1, which for odd ℓ is 13 modulo 16. If H=16, division by 64 gives z²=63ℓ²+1. Here z is even, so z−1,z+1 are coprime odd integers. At least one of them is not divisible by ℓ and therefore divides 63, whence z≤64 and ℓ≤8. The integer divisions by 16 and 64 are valid because divisibility of a square by 4² (respectively 8²) implies the base is divisible by 4 (respectively 8).

For ℓ=2,3,5,7, direct modular powering gives respectively 3639,15553,1,1. The last two moduli 160001 and 614657 are prime by trial division through their square roots. This also handles the excluded even prime and closes every case.

## Reproduction

Run `node four-ell-crt.js` and `node verify-four-ell-crt.js` in the worker arithmetic directory. The first uses a direct CRT basis at each subset. The second lifts congruences one prime at a time in reverse order, with its own modular inversion, distinct root generator and left-to-right powers. For prime data, `node verify-four-ell-primes.js` checks every factor certificate, their product, eligible multiplicities and the four small cases. The descent is a paper argument; no official full-problem Lean verdict is asserted.
