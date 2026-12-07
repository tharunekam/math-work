# A quadratic lower bound for the cycle length

Suppose n>1 satisfies the cycle alternative n−1=c·2^x, with its exact least return c. Put a=v₂(n−1) and s=oddpart(c). Then n=1+2^a s. The case s=1 reduces to a Fermat number by [the explicit power-of-two orbit](fermat.md).

When s>1, put L=ceil(log₂(s)) and m=floor(a/(2L)). Then

    c ≥ m a − L m(m−1).

In particular, the maximum exponent a for a fixed composite search grows on the order of at most the square root of c log(c), outside the Fermat family. The explicit integer inequality is used by the accompanying executable.

## Proof of the bound

Write B=2^a, let d be the multiplicative order of 2 modulo n, and put Q=(2^d−1)/n. The number of one-bits of Q is c. We may assume m≥1. By the choice of L and m, s^(2m)<B since s>1 is odd and therefore s<2^L.

First d>2ma. Otherwise write d=ka+r with 0≤r<a and k≤2m. Since 2^a s≡−1 mod n, the divisibility n | (2^r − (−1)^k s^k) follows. The integer in parentheses is nonzero: if k is odd it is positive; if k>0 is even, its two terms are a power of 2 and an odd integer greater than 1; if k=0 then r=d>0. Its absolute value is at most B/2 + s^(2m)<n, a contradiction.

Thus Q is congruent to −1/n modulo B^(2m). The finite geometric series, grouped in pairs, gives

    Q ≡ Σ_{j=0}^{m−1} [(B − s^(2j)) B^(2j) + (s^(2j+1) − 1) B^(2j+1)]
        modulo B^(2m).

The integers in parentheses lie between 0 and B−1; they are the actual base-B digits. Each even-position digit B−s^(2j) has precisely a−popcount(s^(2j)−1) binary ones. Their sum alone is at least

    Σ_{j=0}^{m−1} (a−2jL) = ma−Lm(m−1),

because s^(2j)−1 has at most 2jL bits. The bound is nondecreasing in a for fixed L; the increments are nonnegative within each interval and positive when floor(a/(2L)) increases.

## Exact rejection by the initial digits

The formal identity in the ring of 2-adic integers is

    −1/n = Q (1 + 2^d + 2^(2d) + ⋯).

It can equally be read modulo each power of 2. The binary block Q repeats from the least significant end, with any high-position zeros retained within each block. If the specified c is the true least return, the integer W formed from the first c set bits of −1/n is exactly Q. Consequently nW+1 must be a power of 2. The converse is unnecessary: after this test the script still verifies the actual least positive return with the original dynamical map.

The executable obtains −1/n modulo successive powers of 2 by Newton inversion, starting from the known inverse 1 modulo 2^a. For a modulus 2^u, the update v←v(2−nv) is correct modulo 2^(2u) because 1−nv(2−nv)=(1−nv)^2. It extends the digit window until it has located the first c ones, which exist by the periodic identity. All arithmetic involving n and the binary words uses BigInt.

The initial 4,096-cycle run with this restriction gave the same 914 exact matches (905 primes and nine composite modular exclusions) as the direct dynamics, as recorded in the adjacent run transcripts. Subsequent ranges retain the independent direct-dynamics check for every candidate passing the digit test.

At c≤8192 the search covers 33,550,337 possible exponent pairs. The analytic bound admits 3,238,211 and the digit test admits 3,300. Direct iteration gives 1,650 exact first returns, including 1,639 trial-division-certified primes. The eleven composites are F_5 through F_13, 92,673 and 143,713. For 143,713 the cycle length is 4491, the quotient (n−1)/c is 32, 137 is a nontrivial factor, and 10^143712 modulo 143713 is 121794. Each composite fails the base-10 test. The largest trial-division-certified prime among the matches is 2652161.
