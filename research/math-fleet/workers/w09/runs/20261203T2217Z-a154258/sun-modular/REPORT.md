# A154258 congruence covers and high-integer search

**No counterexample appeared.** In 6,148,691 odd integers selected by congruences, every integer had at least seven distinct prime residuals. An exhaustive modular calculation also rules out any proposed covering disproof using only primes through 97 for an odd integer above one billion. The calculation does not assert that a prime representation exists for every integer.

## Full target and search space

Zhi-Wei Sun conjectures that every integer n ≥ 5 is p + F_s + F_t² with p an odd prime, s,t ≥ 2, and at least one of F_s and F_t odd. For odd n, both must be odd. These are precisely the Fibonacci indices not divisible by three. Repeated indices are allowed. A single n for which all admissible prime residuals fail would disprove the conjecture. [Author's paper, Conjecture 3.1(i)](https://arxiv.org/pdf/0901.3075#page=8) · [Registered Lean target](https://lefttosolve.com/api/problems/oeis-a154258)

## Uniform modular bounds

For each odd n above the indicated threshold, at least K **distinct** positive differences n − F_s − F_t² have no prime divisor at most B. These differences need not be prime.

| Minimum odd n | B | K | Fixed distinct Fibonacci sums used | Branches visited including base cases |
| ---: | ---: | ---: | ---: | ---: |
| 30,000,001 | 71 | 1 | 275 | 924,646 |
| 1,000,000,001 | 97 | 2 | 417 | 22,080,343 |
| 100,000,000,000,001 | 101 | 3 | 1,008 | 743,816 |

For each threshold L form the fixed set S of every distinct F_s + F_t² ≤ L − 3 with both terms odd before squaring. An element a in S eliminates n as a counterexample if n − a is prime. To test whether **all** differences admit a small prime divisor, condition on each of the 255,255 residues of n modulo 3·5·7·11·13·17. Keep the shifts for which n − a is coprime to that product. Two is automatically excluded because n is odd and a is even.

For any remaining prime q, a choice of n modulo q can remove only shifts in one residue class modulo q. On the current set compute the largest class size for every remaining prime. If their sum is small enough to leave at least K shifts, every choice of the remaining residues is certified. Otherwise choose a prime and recurse on every class whose size could defeat the bound. A class with no shifts can be omitted because conditioning on any occupied class removes at least as many shifts by inclusion. At each child the calculation uses the actual surviving shift set. This exhausts the possible residues. Every base residue passed, with maximum recursion depths 5, 8 and 3 in the respective rows. Since n ≥ L, each surviving difference is at least three. The bound applies to every odd n above L, independently of the search samples.

## Search for a finite disproof

The screen selected congruence classes whose small prime factors eliminate many distinct shifts. It ranked all residues for 3·5·7·11·13·17, then for some ranges retained the best classes under additional primes. Each selected odd n was tested against the admissible finite shifts at the lower edge of its range. Dropping later shifts can only undercount representations. A residual divisible by a small sieving prime was dropped even when it might equal that prime, which can also only undercount. For the retained differences the code uses deterministic Miller–Rabin for the stated integer ranges. The cap of ten witnesses limits counting work.

| Inclusive range | Number of odd integers tested | Fewest prime residuals found before checking all admissible shifts |
| --- | ---: | ---: |
| 1,000,000,001 to 3,000,000,000 | 3,008,745 | 7 |
| 3,000,000,001 to 100,000,000,000 | 1,059,326 | 5 |
| 100,000,000,001 to 300,000,000,000 | 918,010 | 7 |
| 300,000,000,001 to 10,000,000,000,000 | 396,762 | 6 |
| 100,000,000,000,001 to 300,000,000,000,000 | 765,848 | 10 or more |

For the nine inputs with fewer than seven retained witnesses, a separate Python routine regenerated the complete Fibonacci shift set up to the actual input and used SymPy primality tests on every residual. All nine had at least seven prime residuals. The global minimum on the tested set is exactly seven, attained at **2,055,831,561**. Its distinct prime residuals are 1,234,607,909, 1,354,422,803, 1,872,770,659, 2,038,229,407, 2,053,281,149, 2,055,823,619 and 2,055,829,939.

The unsearched classes can still contain counterexamples. An attempted disproof beyond one billion based on small-prime divisibility must also eliminate at least two distinct residuals using primes greater than 97. A positive proof would require an argument that one residual is prime throughout the unbounded range.

## Reproduction

Run `sh reproduce.sh` in this directory with a C++17 compiler, Python, NumPy, SciPy and SymPy. The script regenerates all shifts, wheel classes, search counts, modular certificates, and the final evidence JSON. `cover.cpp` implements the exhaustive modular bound. The three complete certificate files contain the base-residue and recursion counts. `evidence.json` records range totals, lower bounds, and the nine follow-up counts. These computations have no Lean or hosted checker verdict.
