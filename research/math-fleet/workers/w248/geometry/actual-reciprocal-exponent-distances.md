# Exact finite reciprocal exponents have different true signed distances

The two early parabolic constructions on one level in 02604a3039046404a149cfe0d4ecf9b90c90c378 can have different true distances even when both exponents are far and both shortest representatives are nontriangular. At n=54,717 the units 5,017 and −5,006 are inverses modulo n. Their true signed distances are **75 and 74**, respectively, for either central sign. Their genuine shortest-string multiplicities likewise differ, at 101,974,016 versus 14,155,776 signed spellings per sign. Inversion of an element shows that the distances and counts for an exponent t and −t agree, so the table below uses the nonnegative circular absolute value in the second column.

| n | circular exponent | d(+Tᵏ) | d(−Tᵏ) | shortest positive-signed strings | shortest negative-signed strings | shortest projective strings | diagonal-normalized nontriangular candidates examined |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 459 | 43 | 41 | 41 | 1536 | 1536 | 4 | 370634 |
| 459 | 32 | 32 | 34 | 1 | 66 | 1 | 372778 |
| 5007 | 43 | 43 | 45 | 1 | 88 | 1 | 4056493 |
| 5007 | 1048 | 58 | 58 | 32768 | 32768 | 6 | 4035882 |
| 54618 | 43 | 43 | 45 | 1 | 88 | 1 | 0 |
| 54618 | 20323 | 73 | 73 | 65536 | 65536 | 2 | 5379076 |
| 54717 | 5017 | 75 | 75 | 101974016 | 101974016 | 282 | 4059824 |
| 54717 | 5006 | 74 | 74 | 14155776 | 14155776 | 48 | 4058589 |

Each consecutive pair of rows is reciprocal up to sign at its stated modulus. All eight searches used the exact Hensel/CRT integral-lift engine, with the safe archimedean entry and trace cutoffs, and the exact signed integral word-count recurrence at 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449. The calculation restores both diagonal reflections, evaluates the positive and negative integral sign lifts separately (including their possible different pure lengths), and aggregates geodesic strings only over the actual minimum for each convention. At 54,717 the first exponent had 14 minimizing signed integral matrices and the second had two. These are individual true fibres, separately from any complete-level diameter claim.

The full raw per-input minima, normalized population, integral representative counts and one witness for each sign lie in borel-census/reciprocal-far-exponents.json. Run node verify-reciprocal-far-exponents.mjs 54717 to replay the two detailed rows at that level, or omit the argument to run every case.
