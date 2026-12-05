# Two marked squareclasses at parameter 100831

The two squareclasses below each contain exactly one positive input for the cubic with coefficients (1,1209979,122004602529). The norm reduction and the uniform exponent bound are proved in [ExponentClass.md](ExponentClass.md).

| Squarefree parts | Positive input | Positive square root | Reduced representatives |
| --- | ---: | ---: | ---: |
| (44814,3388991529,302494) | 403325 | 98414768622022776 | 81 |
| (13386,722262,28543) | 1927583 | 1028245381504804224 | 81 |

In the second class D = 34536430597. Local congruences leave two conjugate representatives, with rational coordinate 4664671111494 and irrational coefficient ±25100496. Another 91 modular lifts reduce the positive representative to two residue classes modulo a 202-digit integer. The second residue and its distance from the next multiple of the modulus both exceed the explicit 186-digit height bound plus 1000. Thus 0 is the only allowed exponent in the full signed interval. Direct substitution verifies the ordinate. The file class-100831-10-complete.json supplies the exact integers. Run python source_mark_exponent.py 10 1927583 to rebuild the representatives and independently replay the lifted residue certificate.

For comparison, squareclasses 0 and 2 were solved using two Pell projections on distinct quadratic fields. A second implementation re-enumerated all representatives using indexed continued fractions and computed logarithms using rational integer intervals. The two implementations agreed on all 28431 and 3645 selected convergents and the corresponding nearest integers. Class 0 contains no positive input and class 2 contains only 189881. Run python replay_source_gaps.py 100831 2 0 to reproduce the independent check.

The list of fourteen candidate classes also has an elementary derivation. A prime of odd valuation must occur in two factors, and a common divisor of 1+ax and 1+bx divides b−a. Assign each prime dividing a pairwise difference to a compatible pair or to none. This yields 16384 possibilities. Testing square residues modulo 256, then at odd primes through 97, leaves exactly fourteen. This computation gives the same set as the elliptic descent without requiring rank or generator information. At t = 20997716 the analogous elementary computation reduces 65536 possibilities to the same sixteen classes as the elliptic descent. The ordered squarefree triples, allowed prime support, and counts after every test are in the elementary-classes ledgers.

The general indexed enumeration proof is in [IndexedNorms.md](IndexedNorms.md). The independent auditor has also completed the first 9600 models of the complementary prescribed-input census. Exactly 9470 have two positive inputs and 130 have three at all heights. The ten models needing supplemental proofs are listed by index in complete-prefix-9600.json.
