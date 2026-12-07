# All rank-five supports have at least 39 primes

Assume the registered 13313/39937 hypotheses at original parent blob 4a63048e368422a9af0701e96280c39e579e769d, the rank-five classification, and the unitary perfect identity. Write a=v₂(n). The earlier classification forces a+1≥3329 and ω(n) odd. This argument improves the bound from 37 to 39 throughout rank five, including the three former exceptional prefixes. These are mathematical results supported by exact integer computations. The complete registered implication has not been compiled in Lean.

## A size bound using a least residue

Let positive integers q,p,d,t satisfy N=pq and q+1=dt. Define z=p(d+1). Then N+z=pd(t+1). The identity 2q−(d+1)(t−1)=(d−1)(t+1) gives z(t−1)≤2N. Suppose M≥4 divides t+1. Then z is congruent to −N modulo M, and t≥M−1. If N is odd and M is a power of two, the positive least residue u=M−(N mod M) satisfies u≤z. Necessarily u(M−2)≤2N. A single strict inequality in the opposite direction therefore excludes M from t+1 for **every** factor q of N and every divisor t of q+1. This estimate needs neither primality nor a factorization of N.

| Fixed odd integer N | First modulus M=2^m with u(M−2)>2N | Upper bound on v₂(t+1) |
|---|---:|---:|
| A=(13313^64+1)/2 | 439 | 438 |
| B=(39937^64+1)/2 | 491 | 490 |
| C=(2^3328+1)/((2^256+1)13313·39937) | 1524 | 1523 |

The companion JSON contains the exact positive residue, full strict integer difference and nearby columns. The program checks every column through the first success. The Lean source expresses the generic implication and all three numerical instantiations; kernel verification of this new source is pending.

## Counting the new primes

The augmented certificates at 511e49a178f75c2983a1d9d4550b05229e7ab46d supply a prime s_A, respectively s_B, from q_A+1, respectively q_B+1, for suitable q_A|A and q_B|B. Both new primes exceed one million and avoid all five repeated bases and the full containing pool for the selected actual forest. Each is therefore simple. They are distinct from one another and from the nine other compulsory high primes. Indeed every one of the nine is supplied by a distinct prime-power source from q_A,q_B, whereas a simple prime has a unique supplier. Both are also distinct from each of the core and selected low primes by the augmented finite-pool exclusion. Consequently v₂(s_A+1)+v₂(s_B+1)≤438+490=928.

In the 7933 subcase there are at least fourteen additional low simples. Together with the binary prime, the five repeated odd primes, the seven core primes, the nine former high primes, and the two new primes, there are at least 38. Oddness gives 39.

If there are thirteen additional low simples in the 166-element pool of complete-rank-five.md, an exact support of 37 leaves no spare. The seven core and thirteen lows have total valuation at most 13·45+23. The five repeats and seven primary slots charge 12. The two variable secondaries together charge at most (13·45+33−1)+48; when a variable layer has two primaries, the second contributes 1 instead. The low cofactors remain pairwise coprime and use only the actual low set, since s_A and s_B already have their own unique suppliers. With the additional 928 the total is at most 2213, contradicting a+1≥3329.

If only twelve additional low simples occur below the cutoff, they form one of exactly three rows at a76d806f2a4c416117bafc29d30febc37db8c043. At an exact count of 37 there is one spare after the nine prior high and the two new secondary primes. The C source analysis at 9cd7b8e13690457229bc76fa8ad5b7bb9ecc500c forces the spare to be a second simple divisor of C (contribution 1), or a secondary t dividing s_C+1 for the unique simple divisor s_C of C. In the latter case the C bound above gives at most 1523. No supplier collision with s_A or s_B is possible. The exact finite 2-adic scans in valuation-words/README.md bound all contributions other than this spare and the two new primes by 185,162,169. Thus a+1 is at most 2636,2613,2620 in the three cases, all below 3329. This excludes 37 throughout rank five. Combined with the earlier bound and parity it yields ω(n)≥39.

Run `node replay-second-generation-bounds.cjs` for the finite obstruction and the three totals. The registered four-primary reduction and its official stock checker are tracked separately.
