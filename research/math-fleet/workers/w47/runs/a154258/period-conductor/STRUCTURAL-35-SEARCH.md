# Thirty-five-prime search for a full covering progression

This run asks whether an inclusion-minimal covering of every admissible Fibonacci index pair on one parity can have at most 35 distinct odd primes. Its finite input is the pair of previously certified 9·10^18 shift matrices. The original unrestricted 34-slot exclusion remains the separate pointwise least-prime-factor result. This run uses period information that requires coverage of the entire progression.

## Why rows may be excluded

For each cover prime p let T_p be its Fibonacci pair-state period and put r_p=T_p/gcd(T_p,6). Let M be the lcm of the r_p. For any proper subset S of the minimal cover, pick an admissible pair avoiding S, hold the second index fixed, and vary the first by 6 times the lcm of the r_p in S. This preserves admissibility and every avoided prime. For any remaining prime the visited pair states are all distinct modulo the new orbit period r_p/gcd(r_p,lcm(S)). The first Fibonacci value is fixed at any hit; on a fixed index parity it occurs in at most two possible pair states by the Cassini quadratic. Hence a complete unary cover by at most two classes from each residual period is possible for every S.

The hereditary two-residue period theorem of UniversalSpectrum.md therefore applies. In particular v_2(M)+Σ_{q odd}((q−1)/2)v_q(M)≤35. Every partial lcm of selected explicit rows obeys the same inequality. The computation uses this weaker necessary inequality, disregarding the additional unit when M is odd.

For q≥5 dividing D=lcm(6,T_p), the elementary top fibre has at most two hits per column in a q×q grid, so it requires at least ceil(q/2) periods with the maximum q-valuation. For q=7,11,13,17 the complete positive-characteristic tables in EXACT-POSITIVE-CHARACTERISTIC-FIBRES.md replace this by the stronger lower bounds below. The final number on each line applies to every higher valuation as well.

| q | Required number of top periods at successive positive valuations |
|---|---|
| 7 | 9, 12, 13 |
| 11 | 18, 28, 30, 31 |
| 13 | 25, 37, 43 |
| 17 | 40, 57, 72, 73 |

If a partial selection already has maximum positive q-valuation e, the eventual top valuation is at least e. Those selected members currently below e can never be among the top members. Their count cannot exceed 35 minus the minimum threshold over e and higher valuations. The nested rank bounds require at most 32 selected primes below 157, at most 33 below 503, and at most 34 below 2309. The mixed 11×13 grid rules out v_11(D)≥3 together with 13|D at this budget. Every pruning condition is monotone on extending the selected set. These tests treat every remaining slot as potentially available at the most favorable period or rank.

For p≥3 the period generator uses the exact identity test (F_m,F_(m+1))=(0,1) mod p. The initial multiple is 20 at p=5, p−1 in split characteristic and 2(p+1) in nonsplit characteristic. Divide out a prime factor whenever the reduced exponent still returns the initial state, then verify the final period and every prime-factor deletion. The small factorizations use integer trial division. Excluding individually impossible rows leaves 296 of 548 candidate primes for the even-input matrix and 306 of 576 for the odd-input matrix.

## Exhaustive finite search and interpretation

The finite matrix design enumerates every one-prime residue class containing more than four distinct sampled shifts. Each other prime or class is optimistically assigned four arbitrary points. At each node the search either uses a surviving explicit class or proceeds with free slots, exactly as in the original 34-slot solver. Upper bounds from the largest available marginal gains and from nonnegative integral point weights may only cut a branch whose optimistic union already falls short of the uncovered sample. The additional tests described above remove a row only if using its prime would violate a necessary full-period constraint.

A partition fixes the choice for each of 3, 5 and 7: omit its explicit class, or use one of its 3, 5 or 7 possible ordinary classes, respectively. The two parities give 2·4·6·8=384 cases. An omitted class or one giving at most four new hits can be covered by the free-slot allowance. Ninety deterministic small test instances compare the solver against direct enumeration of every omission and class choice with an independent structural-condition implementation. They include both satisfiable and unsatisfiable instances.

A positive solver outcome would mean only that the relaxation admits the sample. A full-family negative conclusion requires all 384 partitions to return false, with the original inputs and exact period/solver source fixed by their digests. The stock upstream A154258 theorem is a pointwise prime-existence assertion and is separate from this conditional-progression analysis.
