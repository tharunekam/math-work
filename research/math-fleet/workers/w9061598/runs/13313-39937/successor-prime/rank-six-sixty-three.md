# All exceptional 10321 rank-six profiles need at least 63 prime divisors

The exceptional branch in this statement includes the assumptions 7933 ∤ n and 8191 ∤ n. The 103 initial profiles in global/RankSixException.md were generated above 8191 using precisely these two exclusions. Having the six specified repeated prime factors alone does not establish this seed coverage. The branch bounds pass unchanged to every configuration satisfying the exclusions or directly certified to enter one of those profiles.

Assume the registered simultaneous 13313/39937 exponent hypotheses and the exceptional classification with six repeated odd primes 13313, 39937, F, P, r and 10321. The earlier rank-six bound is 61, and the number of distinct prime factors is odd. It remains to rule out equality at 61.

The exact reciprocal-forest search in rank-six-34-low.md completed 36,620 profiles at 34 additional low simple primes. Each contradicts the required binary valuation a+1≥3329 by the bound 2164. It also left 562 terminal profiles with 33 low primes and 25 with 32. For the 562 profiles, rank-six-33-tip-obstructions.md forces C to supply the only spare prime through 84 finite Lucas obstructions and 53 exact divisor/Diophantine checks. The total valuation is at most 2919. The independent Lucas-pair and quadratic-algebra recurrences agree on the full stored residues.

Every one of the final 25 prefixes requires another simple prime q<2^54. The complete list of continuations whose q+1 has only known marks comprises 54 rows, from six prefixes; the other nineteen have none. With the augmented 380-candidate pool, 44 trace obstructions and ten final tip-product checks force C to supply the spare prime on every named row. The maximum total dyadic valuation is 2824. The two independent recurrences agree on the 44 residues, including 21 fresh evaluations and the 23 obtained by composition; the six additional Diophantine checks have no hits. These exact computations and rows are in rank-six-late-candidates.md.

For an unlisted q the repeated mark r must divide q+1. Recall r|C, r≡13313 modulo 39936 and r>2^48. With j=(q+1)/r the strict upper bound on q gives j<64. All odd prime factors allowed in this interval are 3,5,7,19,31 and are already saturated, including 31 supplied by 3967+1. Thus j=2^v for some v≥1. The congruences q≡1 and r≡2 modulo 3 force v to be even. Only j=4 and j=16 remain.

For j=4 enumerate r∈(2^48,2^52] with the stated residue; for j=16 use r∈(2^48,2^50]. For r=39936k+13313, a segmented sieve deletes k only when r or jr−1 has a prime divisor at most 50000. Both candidates exceed 50000, so deletion cannot mask a genuine prime pair. Direct exact integer division tests C mod r on every remaining k. The bounds and residues of r are exact safe integers. The second candidate is formed with BigInt wherever a numeric value is emitted, including above 2^53. No surviving r divides C.

| Multiplier j | Inclusive r endpoint | Progression indices | Exact C divisions after the sieve | Divisors |
|---:|---:|---:|---:|---:|
| 4 | 4503599627370496 | 105,722,271,902 | 2,660,441,501 | 0 |
| 16 | 1125899906842624 | 21,144,454,381 | 532,707,042 | 0 |

This excludes every possible unlisted q, hence every one of the 25 remaining prefixes. All cases at support 61 are contradictory, giving ω(n)≥63 under the exceptional rank-six classification. The separate general rank-five floor is 41. These are mathematical deductions with executable integer receipts. Binding the complete forest argument to the original registered Lean declaration remains open.

Run `node replay-rank-six-final-pairs.cjs` for the exact manifest, coverage and totals. Pass `--full` to redo every pre-sieve and every direct bigint division. The input for the earlier j=4 prefix is wide-tail-2p52.json and the new 32 exact intervals are in final-pair-ranges/.
