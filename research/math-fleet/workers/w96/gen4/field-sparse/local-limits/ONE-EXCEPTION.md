# One exceptional mark extends the sharp coefficient-one horizon to seven

Consider nonnegative integer marks with all unordered pair sums distinct, including doubles. At dyadic level k the mark with zero-based index 2ᵏ must be at most (k+1)4ᵏ. All but at most one mark must belong to a single unit-affine Ruzsa component over a prime field, with at most one integer lift of each nonzero label. In this class the largest attainable horizon is **7**. The corresponding maximum with no exception is 5. These bounds concern the field construction used in our finite certificate. The classical exponential graph is due to Ruzsa. [Pure-graph classification and normal form](AFFINE-GRAPH-OBSTRUCTION.md) · [Ruzsa, §4](https://doi.org/10.4064/aa-65-3-259-282)

## A 129-mark witness

Over the field of 137 elements use generator 67, inverse multiplier 16593, and rotation 10471. Every regular mark x decodes to d=16593(x+10471), with d congruent to 67ᵈ modulo 137. The single exception is 0. The normalized graph is 67ʲ=1+16j modulo 137, with j=x−1 measured from the first regular mark. The selected marks have the following ranks.

| Level k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Mark at index 2ᵏ | 1 | 5 | 36 | 251 | 1,232 | 3,258 | 8,826 | 32,733 |
| Upper bound | 1 | 8 | 48 | 256 | 1,280 | 6,144 | 28,672 | 131,072 |

The receipt records all 129 marks. The verifier checks the decoding, the 128 distinct regular labels, and all 8,385 unordered integer sums. Positive attainment uses only these direct checks. [Exact witness and sieve output](one-exception.json)

## Excluding level eight

Level eight requires 257 distinct marks and hence at least 256 different field labels. Thus p>256. There are at least 2, 3, 5 and 9 marks through 1, 8, 48 and 256 respectively. After the possible exception is removed, subtract the first regular mark. The remaining regular offsets contain 0,d,e,z with 1≤d≤8 and d<e<z≤48. There are at least five distinct offsets greater than e through 256, including z. Subtracting the first mark only relaxes these upper bounds.

For a primitive base G and nonzero slope s the regular offsets satisfy Gʲ=1+s j modulo p. In particular Gᵈ≠1. For j>d the common root G must satisfy

    Fⱼ(T) = d(Tʲ−1)−j(Tᵈ−1) = 0 (mod p).

With g=gcd(d,j) the integer polynomial Fⱼ is divisible by (Tᵍ−1)². Write Pⱼ for the primitive part of the quotient. Its content divides d, and Tᵍ−1 is nonzero at G. Thus Pₑ and P_z both vanish at G. The 7,104 nonconstant-anchor integer resultants are nonzero, and each relevant prime divides the resultant for at least one triple. Constant Pₑ=±1 already excludes a root.

For each resultant, remove the prime divisors through 256. Polynomial Euclidean division processes the remaining modulus without factoring it. If a leading coefficient has nontrivial gcd b with the modulus M, continue modulo b and modulo the part of M coprime to b. Those branches partition the prime divisors of M. Unless a split is needed, each division uses a unit leading coefficient and so agrees with polynomial Euclid over every underlying prime field. The surviving branch yields the monic common gcd of Pₑ and P_z for each prime on that branch.

For every e<j≤256, evaluate Fⱼ on this common gcd by polynomial remainder. A prime can supply offset j only if the gcd has a nonconstant common factor with that remainder modulo the prime. The verifier counts the possible offsets by gcd and lcm of prime supports. Initially D₀=M and D₁ through D₅ are one. For the prime support Vⱼ of the next offset replace Dᵢ by lcm(Dᵢ,gcd(Dᵢ₋₁,Vⱼ)), in descending order. A prime divides the final D₅ exactly if it occurs for at least five offsets. Using different common roots at different offsets may retain extra primes at this stage, which is safe for the upper bound.

For d=1,…,8, the numbers of resultants are 1035, 991, 948, 906, 865, 825, 786 and 748. Only d=6 retains a prime, namely 281. At this prime a direct scan over all nonzero bases, and the slopes (Gᵈ−1)/d for 1≤d≤8, gives exactly one line with the required early counts. It has G=248, s=160, and offsets 0,6,44,47,135,150,152,195. The base has order 140. A unit-affine Ruzsa component over this field requires order 280, which excludes the final possibility.

Run `python3 check_one_exception.py` to reproduce the full integer proof and witness, or add `--witness-only` for the direct lower witness and final field scan. SymPy computes integer polynomial quotients and resultants. The other checks use integer arithmetic. The Python verification was completed December 5, 2026. This computation has no Lean kernel receipt. [Verifier](check_one_exception.py)

## The exact exception count at level eight

Allowing two exceptions attains level eight. Use p=269, primitive generator 86, inverse multiplier 2949, rotation 7233 and exceptional marks 0 and 1. The 255 regular marks occupy distinct nonzero field labels. Measured from the regular anchor 3, they satisfy 86ʲ=1+259j modulo 269. The nine rank values are 1, 3, 37, 256, 1258, 5804, 14527, 41311 and 142793. The bound at level eight is 589824. The verifier checks all 33153 unordered pair sums, and a separate positive-difference check gives 32896 distinct positive differences. Thus the minimum number of exceptions is zero through level five, one at levels six and seven, and two at level eight. This last witness establishes attainment at eight. Its sharpness follows from the one-exception obstruction above. [Complete witnesses](one-exception.json)

## How the number of exceptions must grow

Fix D≥1 and permit K arbitrary exceptional marks. If a single component and these marks reach horizon H with bound D(k+1)4ᵏ at every level, then K+1 is at least a constant depending only on D times √H/log(H+2). Indeed one may assume K<2ᴴ⁻¹ and H≥4, since the other cases already satisfy the claim. There must be at least 2ᴴ+1−K regular labels, so log p is at least a constant times H. Choose the smallest k with 2ᵏ≥K+3. If k>H, then K>2ᴴ−3, already sufficient. Otherwise four regular marks occur by L=D(k+1)4ᵏ. The four-mark inequality gives log p≤2L log(6L³). Since 2ᵏ<2(K+3), this bounds H by a constant depending on D times (K+3)² log²(K+3). If K≥H the asserted lower bound follows directly; for K<H, replace log(K+3) by log(H+3) and rearrange. The same argument works with independently chosen progression windows using the progression form of the four-mark bound. [Four-point and progression inequalities](AFFINE-GRAPH-OBSTRUCTION.md)
