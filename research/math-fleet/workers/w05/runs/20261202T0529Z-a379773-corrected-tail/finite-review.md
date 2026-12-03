# Independent audit of the finite record comparison

**Verdict.** Exhaustive enumeration excluded every nonpowerful record larger than B = 293,388,480,000 with between one and sixteen prime exponents greater than one. Combined with the [unbounded argument](global-tail.md), this covers every positive integer, apart from the explicitly excluded initial segment. The corrected positive-index OEIS statement begins at term 69. The registered Lean definition admits zero, shifting this to formal index 70.

## Independent calculation

For each cardinality r from one to sixteen, I constructed the successive primes by trial division, computed the exponent cap independently, and enumerated exponent vectors backward from the final coordinate. The smallest exponent was at least two, the first was at least three, all exponents were nonincreasing, and every exponent obeyed its individual cap. For each candidate, I first checked the scores after increasing any one exponent and omitting the final singleton prime. I used the four product factors at the incremented exponent rather than the derived score-difference inequality. This local test was disabled at r=1, when its competitor would be a prime power.

For the remaining candidates I constructed the positive integer exactly with GMP, first checked the fixed threshold, then compared every remaining candidate with the supplied 51 eligible witnesses. The validator evaluated each bank score independently using four flags recording whether an oriented factor exponent vector contains a zero and an entry greater than half the corresponding product exponent. These two conditions jointly count the required unordered divisor pairs, as proved in the global argument. For a bank dominator the validator requires a strictly smaller integer and at least the candidate's score. The bank members need not themselves be records or powerful. All fifty-one have at least two distinct prime factors and at least one exponent of three or more.

| Classification | Vectors |
| --- | ---: |
| Admissible exponent vectors checked | 82,338,172 |
| Dominated by a one-exponent increment | 82,044,949 |
| Remaining at or below B | 357 |
| Remaining strictly dominated by a bank integer | 292,866 |
| Uncovered | 0 |

The fixed-width candidate score products are bounded by 1,390,562,093,895,975, the largest product of caps for these sixteen ranks; the program checks this per rank. Even a one-coordinate increment multiplies any product by at most two. The signed differences of the four terms therefore remain far inside the signed 64-bit range. The bank values, bank scores and candidate integer values all use arbitrary precision. The [CSV](finite-review.csv) reports the five counts separately for each r.

The existing literal disproof and its finite prefix arguments were submitted by @xor2k in PR 113447 at commit 6ff3c495df1585d5683b918829c3a394b5e7ce78. Its proof identifies the positive exceptional threshold at canonical index 69 and gives the score in terms of four products. The new finite and unbounded comparisons concern every positive record strictly beyond that exceptional value. [Existing literal disproof](https://github.com/lefttosolve2/open-math-agents/pull/113447)

## Replay

With GMP development headers and g++ available, compile and run the [independent verification source](verify_finite.cpp) against the [51 witness vectors](bank51.txt).

```bash
g++ -O3 -std=c++17 verify_finite.cpp -lgmpxx -lgmp -o verify_finite
./verify_finite < bank51.txt > replay.csv
cmp replay.csv finite-review.csv
python3 tail.py
```

The mathematical statement that all later record setters are powerful is verified here by ordinary number theory and exhaustive integer computation. The files contain no complete Lean proof of that strengthened assertion.
