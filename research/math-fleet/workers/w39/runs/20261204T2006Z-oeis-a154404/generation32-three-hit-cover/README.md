# A twelve-prime obstruction to the restricted two-coordinate route

This is a finite exact counterexample to a proposed *restricted-index sufficient condition*, not a counterexample to Hou–Zeng. The full registered theorem remains open.

Take the following distinct odd primes and nonzero target residues, with pair periods dividing 720:

|p|R mod p|exact pair period|
|---:|---:|---:|
|3|2|8|
|7|1|16|
|11|1|10|
|17|15|36|
|19|2|18|
|23|15|48|
|31|2|30|
|41|8|40|
|61|22|60|
|107|99|72|
|2521|2513|120|
|103681|576|144|

The CRT gives the odd residue R=6366761441734673089265 modulo M=7442237411386500442566 (twice the product of the twelve primes).

For every integer u coprime to 720 and m in {3,6}, at least three of these twelve primes satisfy F_(m*u)=R (mod p). Proof: every relevant pair period divides 720, and the union of the restricted index classes 3u and 6u modulo 720 has exactly 96 members. Exact recurrence evaluates each of them: 72 have three hits, 24 have four. Independently, fast doubling checks every unit class for both multipliers and verifies the entire recurrence table. The prime tests are exact trial division, not probable-prime tests. The residue and modulus are verified by integer CRT.

Therefore the generation-27 odd-target unrestricted wheel cutoff for this **specific restricted-unit two-coordinate test** cannot exceed 11. In particular one cannot prove the 12-prime version by improving the expectation or correlation estimate alone: the asserted restricted witness does not exist for this residue. The 11-prime cutoff remains unestablished. This certificate does not rule out unrestricted Fibonacci indices, more than two Catalan coordinates, or a different argument. Indeed among all 240 parity-compatible indices (multiples of 3 modulo 720), 130 have fewer than three hits, including 50 with zero hits; s=9 has one hit. This makes the distinction explicit.

## Reproduction

  python cover_verify.py > cover_result.json

The finite certificate is independent of optimization. The discovery program cover_search.py uses SciPy MILP and SymPy to find residue assignments in the bounded prime inventory dividing gcd(F_T,F_(T+1)-1). The command python cover_search.py 720 3 200000 returned a 12-prime feasible assignment. Solver claims of optimum or infeasibility are not part of the theorem or a global lower bound. Bounded attempts (360,3), (720,1), (1440,1) reported infeasibility and (1680,1) timed out at eight seconds; do not interpret these reports as certified exclusions. The exact positive witness above is fully replayed without those dependencies.

Dependencies and credit: generation 27 restricted unit wheel and generation 31/32 conditional fiber estimates, using the established Fibonacci pair-matrix period notation. No upstream filing, no Lean or independent analytical review.
