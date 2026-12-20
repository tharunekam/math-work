# Consecutive prime-residue covers at 128257 and 128959

The final residue vectors cover 1 through 836729 using the first 12,007 primes, and 1 through 838381 using the first 12,070 primes. The Chinese remainder theorem turns each assignment into one translate of the corresponding primorial wheel. In the notation of Erdős problem 687(i),

    Y(128257) ≥ 836729,       Y(128959) ≥ 838381.

For each vector the two exterior sites, 0 and the stated gap width, avoid every row. These are lower bounds at fixed cutoffs. No upper bound at either cutoff is claimed.

| Largest prime | Prior gap width | Final gap width | Moves | Covered interior sites | Total incidences |
|---:|---:|---:|---:|---:|---:|
| 128257 | 836706 | 836730 | 2 | 836729 | 2282440 |
| 128959 | 838310 | 838382 | 7 | 838381 | 2287393 |

A donor row can become available when each of its private sites can be paired with a different single-owner anchor under a different reserve prime. Choose the indicated new reserve classes to cover those pairs, then assign unused touched reserve rows to the remaining touched anchors. Move the donor to an exterior uncovered site. Because row changes can also affect multiply covered sites, the verifier checks the full interval after each move. It also checks all private sites of each donor against the original multiplicities for that move. The two 13-fold examples and general stability theorem in the neighboring stability directory concern different intermediate assignments.

Run `python3 -I verify.py` from this directory or give its full path. The verifier regenerates the ordered prime lists by trial division, starts from the vectors merged in [math-work #483](https://github.com/tharunekam/math-work/pull/483), applies the published edits, and checks every residue and every interval site after every move. The finite incidence calculation and the arithmetic implication are explicit. A separate Lean replay is needed to attach an original kernel receipt to these new precise numbers.
