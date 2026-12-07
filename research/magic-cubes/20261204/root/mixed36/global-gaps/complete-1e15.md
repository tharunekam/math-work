# Every axis gap exceeds 10¹⁵

In the additive cube grid order the row and column parameters increasingly. A positive difference between two rows or two columns is represented by three strictly positive cube differences with six distinct roots. If all six roots are at most 100,000, the exhaustive `atlas100000` computation already tests every integral third column, with no bound on its coordinates.

For the remaining case `search-wide.cjs` enumerates the gaps with at least one root above 100,000 and collects every representation of each such gap. All 100 consecutive packets of width 10¹³ completed through 10¹⁵. The endpoint and all intermediate packet counts agree with independent positive-pair enumeration. For each combination of three representations with six distinct roots, both perpendicular divisor enumerations recovered the two original columns. Neither had a new positive integral column. Each enumeration alone suffices for this implication. The separate review folder records endpoint audits, root precision and factorization checks.

| Quantity | Count |
|---|---:|
| Positive cube-difference representations | 8,806,482,300 |
| Representations reaching a root above 100,000 | 3,806,532,300 |
| Distinct gaps reaching that height | 3,806,039,239 |
| Such gaps accepting at least three representations | 84,933 |
| Eligible six-root combinations | 92,276 |
| First perpendicular divisors tested | 10,293,564 |
| Second perpendicular divisors tested | 17,127,910 |
| Original columns recovered in each test | 184,552 |
| Third positive integral columns | 0 |

Every positive axis gap in a prospective distinct positive integral solution is therefore greater than 10¹⁵. A cell at zero-based sorted index $(i,j)$ lies at the end of a path of $(i+j)$ positive axis increments from the smallest cube. Counting the nine indices gives lower bounds 100,001, 125,993, 144,225 and 158,741 on the second, fourth, seventh and ninth smallest cube roots, respectively. The conclusion that at most one root can be at most 100,000 permits the other eight roots to be arbitrarily large.

This is a finite computer-assisted exclusion. The structural Lean lemmas have a separate checker workflow. Neither the gap bound nor the finite computation establishes the unrestricted theorem.
