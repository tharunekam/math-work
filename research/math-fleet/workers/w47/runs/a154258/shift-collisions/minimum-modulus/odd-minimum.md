# Least numerical modulus for an odd progression with unique prime witnesses

The least even modulus which admits an odd residue of OEIS A154258 with a unique ordered pair (s,t) for each appearing odd prime is **4,119,222,030**. Exactly **28** odd residues have this property at the minimum. Together with the independently determined [even minimum](minimum-modulus.md) of 179,096,610, this settles the minimum numerical modulus for each individual input parity. It also gives the unqualified least modulus for the existence of any uniqueness progression, namely 179,096,610: an odd candidate smaller than that would, on refinement modulo twice its modulus, give an odd-input progression below the odd minimum.

The exact minimizing odd residues in increasing order are

    127499697, 165648863, 284526861, 358088733, 543329853, 934809087, 1142334867, 1310696103, 1456481931, 1470552687, 1608903207, 1765276383, 2063184027, 2095405923, 2257639827, 2341996737, 2549522517, 2839534077, 2863669581, 2877740337, 2996561241, 3016090857, 3255364233, 3470371677, 3502593573, 3528990383, 3664827477, 4022730483.

The odd factorization at the numerical minimum is 3 · 5 · 7 · 11 · 23 · 31 · 41 · 61, with one additional factor of 2. This is a minimum on the numerical modulus. A larger modulus can attain the earlier minimum seven on the number of odd prime factors, as in [the original seven-factor result](../SevenOddPrimeFactors.md). That work already exhibited one of the 28 residues, 284,526,861, and did not assert a minimum numerical modulus.

## Exact lower certificate

Use the congruence necessity in the [even proof](minimum-modulus.md). A prime factor of the modulus must hit every admissible duplicate shift. If some shift is missed, its residual class is reduced and the prime number theorem in arithmetic progressions supplies infinitely many genuine repeated prime witnesses in the proposed progression. Only the squarefree radical matters for this necessity; additional prime powers never repair a unit residual.

The previous search excluded all odd residues for radicals ≤179,096,610. Seven distinct odd factors are necessary by the archived unrestricted-prime lower bound. The product of 2 and the first nine odd primes exceeds 4,119,222,030. Enumerating all increasing prime supports recovers 244,134 radicals up through the ceiling, 241,484 with seven distinct odd prime factors and 2,650 with eight. For the remaining 242,562 radicals, the packed-mask search assigns one forced prime residue at an uncovered shift, pruning by the sum of the remaining maximum capacities. The condition for success, the admissible 95-element sample, and the completeness argument are those in the even proof. The extension evaluated 197,449,416 nodes.

Only 185 finite assignments on 58 radicals survive. For 157 assignments there is an explicit additional shift with residue coprime to the whole radical, all with family index at most 169. Their full CRT coordinates and witnesses are in the replay. The other 28 all have the asserted largest radical. There is no smaller radical whose only obstruction is equality to a prime divisor, so no prime-power lift below the minimum can work. For each surviving assignment, all 240 A phases, 80 admissible B phases, and six boundary shifts have nonunit residuals modulo the entire product. None of the residuals equals an odd prime divisor modulo that product. This rules out every possible repeated prime at every member of each progression.

A second verification builds the Fibonacci sequence modulo the entire 4,119,222,030, checks the returning pair, reconstructs the CRT residue independently and directly compares with the list of prime divisors. It also computes all original prime representations at the first member by trial division. All 28 examples are nonvacuous.

The general density theorem applies on each of these 28 classes. Their conditional first-moment coefficients range from 1.5118200 at residue 2257639827 to 1.8481411 at residue 2877740337; the exact integer phase counts are in the JSON. The least-modulus proof is a written proof with exhaustive exact arithmetic. A native Lean source for the positive uniqueness direction is tracked separately.

## Reproduction

Run `node odd-modulus-search.cjs 4119222030 179096610`. The progress stream records the last radix range completed. The output contains all finite assignments, complete-orbit tests and any cases requiring a prime-power check. The independent `verify-odd-minimizers.cjs` reconstructs all 28 modular and first-member checks from the coordinates stored in `odd-minimum.json`.
