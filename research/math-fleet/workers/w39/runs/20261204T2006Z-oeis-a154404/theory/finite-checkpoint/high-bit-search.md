# Full-height finite searches on two disjoint bit ranges

The search used odd N, positive Fibonacci terms indexed from s=2 and distinct Catalan values from t=1. For each fixed interval, all distinct even shifts Fₛ+Cₜ below its upper end were generated. A chosen residue mod each small prime screened a shift for every target in the CRT progression. The second sieve counted further surviving residuals using primes through a recorded cutoff. Shortlisted targets were screened with GMP. Counting distinct prime-producing shifts can differ from the registered count of triples. Reported exact single-number counts below use an independent enumeration of all (s,t), checking the residual itself in each case, including residuals equal to wheel primes.

| Band | Initial wheel | Whole-band shifts after its sieve | Actual targets ranked | Shortlisted GMP tests | Smallest number of distinct probable-prime shifts on shortlist |
|---|---:|---:|---:|---:|---:|
| [2^128,2^129) | All primes through 79 | 386 | 2,097,152 | 2,048 | 14 |
| [2^65,2^66) | All primes through 31 | 204 | 183,951,924 | 73,728 | 5 |
| [2^65,2^66) | All primes through 37 | 190 | 4,971,673 | 8,192 | 6 |
| [2^65,2^66) | A bit-budget search ending at 41 | 184 | 4,486,633 | 8,192 | 6 |

The progressions using primes through 31 and 37 disagree at residues modulo 5, 7, 11, 13 and 31 and are disjoint. The rank files and input records are identified in `high-bit-search-receipt.json`. The preliminary sieve ranking is a heuristic selection technique. It does not certify the exact minimum over every target ranked. In the 129-bit experiment even the shortlisted positive prime counts should be read as probable-prime counts.

**Exact count for the best 66-bit candidate.** At N=45,630,229,389,144,916,165 the registered count a(N) is exactly 5. The complete triples are in `best-66bit-candidate.json`. `exact_small_candidate.py` regenerates them using all Fibonacci and Catalan pairs and the first twelve strong prime bases. Theorem 1.1 of [Sorenson–Webster](https://arxiv.org/pdf/1509.00864#page=2) makes this primality test deterministic for all numbers below 318665857834031151167461, in particular throughout the 66-bit band.

**A progression exhausted for positivity.** A separate C++ sweep tested every term

    N = 36,893,493,234,303,023,683 + 7,420,738,134,810 k,   0 ≤ k < 4,971,673.

The executable found an eligible shift with a rigorously prime residual at every term. The 4,971,673 corresponding shift indices were written as unsigned little-endian 16-bit values, with SHA-256 abaef247ca52ec447e369f5b50d042fab58203545142958c16c8459cf6a119c5. The receipt `exhaustive-66bit-receipt.json` records the interval, input hash, exact prime bound, file size and 258 independently rechecked Python witnesses. The deterministic C++ source is `exhaust_pair_progression.cpp`; its preliminary GMP probable-prime test is used only to reject candidates before all twelve strong bases are explicitly checked. The list of eligible shifts was checked to be a subset of the actual Fibonacci-plus-Catalan sums. This exhaustion verifies a representation on the specified progression only.

None of these searches found a counterexample to Hou–Zeng. The five-representation target in the 66-bit band does not improve the team's separate three-representation examples at smaller inputs.
