# Almost-all short windows for a fixed semigroup of 21 primes

Write (F_0=0,F_1=1) and (F_{i+2}=F_{i+1}+F_i). Let S be the 19 odd primes in the table below. For every modulus q whose prime divisors belong to S together with 2 and 5, every compatible input parity and residue class, and q ≤ c log X, the endpoint matching conclusion of [ALMOST-ALL-SHORT-WINDOWS.md](ALMOST-ALL-SHORT-WINDOWS.md) holds with constants uniform in q. For almost every integer start in [X,2X], simultaneously for all such moduli and all X^(1/20+δ) ≤ H ≤ X, at least c′H/q inputs each have at least c″log X pairwise index-disjoint representations by a prime plus F_s plus F_t² in the stated separated index bands. Constants may depend on the fixed prime set, δ and the bands. Choose both separated summand bands o(H) so that a common prime interval is available for every selected pair. The exception count is O_{A,δ}(X/(log X)^A) for every fixed A. This uses Jia's quantitative almost-all short-interval prime theorem. This analytic conclusion is a paper proof.

## A local estimate for every displacement

Set M=lcm(2,q). The effective residue r modulo M incorporates input parity. The following estimate is pointwise in the integer displacement z, with no distribution hypothesis on z. For any s- and t-index intervals of length at least c₀m and M≤c₁m, there are at least c₂m²/M pairs in these intervals for which F_s+F_t² ≡ z (mod M) and F_s is odd. The constants depend on c₀ and the fixed finite S. The unchanged band separation in the application gives distinct shifts for distinct pairs where the underlying incidence lemma requires it.

For p∈S write T_p=2^{e_p}h_p for its Fibonacci period. The replay checks the following finite facts.

1. Each e_p equals 1 or 2. The h_p are pairwise coprime, prime to 30, and T_p is prime to every member of S.
2. For each even index class i modulo 2^{e_p}, each index class j modulo 2^{e_p}, and each z modulo p, there exist s∈i, t∈j with F_s+F_t² ≡ z (mod p) and p does not divide (F_{s+T_p}−F_s)/p. The quotient is an integer. Its nonvanishing is computed directly from Fibonacci recurrence modulo p².

The table gives the minimum number of pairs in one full period, taken over every allowed i,j,z. The accompanying [Python verifier](decimal_extra_prime_cover.py) checks genuine periods, primality, cross-coprimality and the complete residue census. It uses only the Python standard library.

| p | T_p | 2-part | odd part | minimum |
|---:|---:|---:|---:|---:|
| 13 | 28 | 4 | 7 | 1 |
| 37 | 76 | 4 | 19 | 2 |
| 59 | 58 | 2 | 29 | 7 |
| 157 | 316 | 4 | 79 | 27 |
| 179 | 178 | 2 | 89 | 28 |
| 193 | 388 | 4 | 97 | 34 |
| 269 | 268 | 4 | 67 | 4 |
| 277 | 556 | 4 | 139 | 50 |
| 373 | 748 | 4 | 187 | 70 |
| 397 | 796 | 4 | 199 | 73 |
| 457 | 916 | 4 | 229 | 88 |
| 479 | 478 | 2 | 239 | 92 |
| 613 | 1228 | 4 | 307 | 124 |
| 619 | 206 | 2 | 103 | 4 |
| 673 | 1348 | 4 | 337 | 138 |
| 677 | 452 | 4 | 113 | 4 |
| 719 | 718 | 2 | 359 | 143 |
| 733 | 1468 | 4 | 367 | 155 |
| 757 | 1516 | 4 | 379 | 158 |

Choose t₀=0 when z is odd and t₀=1 when z is even. Then z−F_{t₀}² is odd. Choose s₀∈{2,4,8,10} to represent it modulo 8. Their Fibonacci residues are 1,3,5,7 respectively. Initially constrain t≡t₀ (mod 12). For each p, use the local table with classes s₀ and t₀ modulo 2^{e_p} and with target z. This chooses s_p,t_p modulo T_p. The t-congruences and the class modulo 12 are compatible by the Chinese remainder theorem, since all odd h_p are pairwise coprime and avoid 3. Thus a fixed positive proportion of all t in the given band satisfies all these conditions. Fibonacci has period 12 modulo 8, so each such t leaves z−F_t² unchanged modulo 8; it leaves this target equal to F_{s_p} modulo each p. Fix such a t and write y=z−F_t², interpreted by residues if it is negative.

For a=v₂(M), put a′=max(a,3). Lift the binary congruence starting at s₀ to obtain an index s₂≡s₀ (mod 12) with F_{s₂}≡y (mod 2^{a′}). Indeed the binary block lift at exponent k≥3 shifts the index by 6·2^{k−2}, a multiple of 12, and changes an odd Fibonacci value by exactly 2^k modulo 2^{k+1}. Its preservative period modulo 2^{a′} is 6·2^{a′−2}. Both identities are proved by the binary matrix identities in DecimalBinaryLift.lean. Enforce s≡s₂ modulo that period together with s≡s_p modulo T_p. The compatibility follows from s₂≡s₀ (mod 12), the choice of the p-local classes, and pairwise coprimality of the odd parts. If b=v₅(M)>0, choose any Fibonacci representative of y modulo 5^b whose index lies in the current class modulo 4. This is the quinary digit lift in DecimalQuinaryClasses.lean. Its period 4·5^b has gcd at most 4 with the present combined period. The CRT now gives one index n and period D with F_n≡y modulo 2^{a′}5^b, n≡s_p (mod T_p) for every p, p∤D for each p, and D≤C·2^a5^b. For b=0 leave out the quinary congruence and use the preceding period. The constant C is fixed for S.

It remains to lift prime powers without restricting the free t further. Use the Fibonacci transition matrix Q, with Q^T_p=I+pU_p over the integers. For j≥1 and any index v≡s_p (mod T_p), binomial expansion for the odd prime p gives

    Q^(D p^(j−1)) ≡ I + p^j (D/T_p) U_p  (mod p^(j+1)).

For j=1 this is the binomial expansion of (I+pU_p)^(D/T_p). For the induction raising I+p^j V to the pth power raises the first term by one p-adic place, and all higher terms are divisible by p^(j+2), also at j=1 since p is odd. The induced first-coordinate derivative at v is (D/T_p)(F_{s_p+T_p}−F_{s_p})/p modulo p. It is nonzero by the table and p∤D. The p choices v+uD p^(j−1), 0≤u<p, therefore attain every compatible digit of F_v modulo p^(j+1). Starting at n, induction for c_p=v_p(M) produces a class of the common index parameter k modulo p^{max(c_p−1,0)} such that F_{n+Dk}≡y (mod p^{c_p}). The matrix identity also shows every k in that class retains the congruence. Glue these parameter classes by CRT across S. The resulting s-index progression has period at most D·∏ p^{max(c_p−1,0)} ≤ C M. It contributes ≫m/M indices for each previously selected t, proving the local estimate for every z.

## Applying the prime interval and collision estimates

Take an ordinary prime ℓ in Jia's common short interval, shared across the small ordinary summand band as in [ALMOST-ALL-SHORT-WINDOWS.md](ALMOST-ALL-SHORT-WINDOWS.md). Both shift bands are o(H), so one common interval serves both indices. The local estimate at z=r−ℓ gives ≫m²/M admissible pairs for every single prime, hence ≫Hm/M total incidences, with m=log X. The usual unrestricted degree-square estimate for a fixed progression is O(HmM/φ(M)²). Since M has prime factors in the fixed set S∪{2,5}, this is O(Hm/M) uniformly. The matching inequality and the maximum ≪H/M candidate inputs in the progression give ≫H/M inputs each with ≫m matching edges as in the earlier proof. No prime number theorem for growing progressions enters.

For a macroscopic squared band, a common interval is available for the ordinary index only, so the primes can depend on t. The finite choice of the t-class depends on r−ℓ modulo 8∏_{p∈S}p. A framework in which the prime interval varies with t must account for that dependence. The earlier all-decimal proof, which permits every macroscopic t of the required parity to work for each prime, retains its stronger squared-band range. Extending the 21-prime result to a squared band larger than H requires a separate argument on fixed-modulus prime distribution or an admissible t condition pointwise for every residue of the prime.

## Extension to a 64-prime semigroup

The same proof applies with S equal to the following 62 primes, with 2 and 5 adjoined as before. All 64 exponents may vary independently.

13, 37, 59, 157, 179, 193, 269, 277, 373, 397, 457, 479, 613, 619, 673, 677, 719, 733, 757, 839, 877, 977, 997, 1019, 1093, 1153, 1213, 1319, 1453, 1511, 1579, 1619, 1657, 1699, 1873, 1877, 1933, 1949, 1979, 2017, 2099, 2137, 2333, 2459, 2473, 2557, 2579, 2593, 2659, 2777, 2797, 2819, 2857, 2879, 2917, 2999, 3119, 3217, 3253, 3517, 3557, 3733.

The supplementary [finite verifier](decimal_extended_prime_cover.py) checks exact periods, all required pairwise coprimalities, the invertible first-order derivative and every translated sum residue in every prescribed pair of index classes. It shortens each search once every residue has a witness. The [replay table](decimal-extended-prime-expected.txt) gives the period and exact two-part for each prime, together with the largest number of nonsingular ordinary-index rows used in any local index-class pair. At most 139 such rows were required. The original nineteen-prime table additionally records multiplicities for its smaller set.

In particular, every residue of every such modulus occurs as an odd Fibonacci number plus a Fibonacci square in any two prescribed index intervals of length at least a sufficiently large constant times the modulus. This supplies the pointwise prime argument above even for moduli with more than 35 distinct odd prime factors. The two-o(H)-bands restriction from the preceding section continues to apply. For Q large the number of different eligible q≤Q is at least a constant times (log Q)^64. Indeed, independently allow each exponent to range from zero to floor(log Q/(64 log p)); their products are distinct by unique factorization and lie below Q.

For the distribution of individual Fibonacci values in the p-adic integers, see Nicholas Bragman and Eric Rowland, [Limiting density of the Fibonacci sequence modulo powers of a prime](https://doi.org/10.1007/s40993-025-00667-1). The present finite criteria use two independently indexed summands and prescribe the allowed index classes.

## Constructing the indices

The [witness constructor](decimal_shift_witness.py) implements the two index congruences, successive digit lifts and final prime-power CRT. It accepts any positive modulus supported on the 64 primes, any integer displacement and optional independent lower bounds on the two indices. It recomputes both Fibonacci values by fast doubling and checks the requested congruence and oddness of the ordinary summand before returning. For example, `python3 decimal_shift_witness.py 371293 123456 --ordinary-start 1000 --square-start 2000` finds a pair for 13⁵.

The [cross-checked example](decimal-constructive-example.json) squares the product of all 64 primes to give a 379-digit modulus. Starting both index intervals above 10³⁰, the explicit solution has a 355-digit ordinary index and a 165-digit squared index. All integers are stored as decimal strings for exact interchange. The Python self-test compares these indices and periods against a separately implemented arbitrary-precision construction, in addition to checking the final Fibonacci congruence directly.
