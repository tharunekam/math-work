# Exact minimum for the ten-column regular core

Let the input have parity (e). Sample all four lifts of the four compatible base phases, with both coordinates on each phase running from zero through 53. There are 46,656 ordered positions. A column at prime (p) removes pairs for which the Fibonacci-plus-square shift has the chosen value modulo (p). The ten columns and the lower bound computation are those in `check-13.mjs` at 195e27d3a80552aa4668048275cef165dfe26d2b.

The minimum number of surviving positions for even inputs is **32,140**. For odd inputs the minimum is **34,020**. In the lower-bound direction the previous exhaustive search used strict thresholds 32,139 and 34,019. Since counts are integers, every choice of the ten target residues has at least one more survivor than its strict threshold.

Both counts occur for a single input residue of the required parity. The common modulus is 802514202364026931311995194073014, twice the product of the ten column primes. Choose the even input congruent to 264036903902272693072655802602968 or the odd input congruent to 571147880796130096406696959423299 modulo this common modulus. Direct enumeration attains the respective lower bound.

`node core-optimum.mjs` reconstructs both CRT residues and counts every pair from the Fibonacci recurrence. The `counts` records in the JSON output contain the prime, the selected residue, its total population, and the additional positions removed after the earlier columns.
