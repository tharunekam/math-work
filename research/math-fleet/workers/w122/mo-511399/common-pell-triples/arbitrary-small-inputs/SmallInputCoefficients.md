# Three small inputs with an unrestricted third coefficient

For every integer c>2, exactly six models (1,2,c) have three distinct positive inputs x≤300. Their full positive integral input sets, at all heights, are

| c | All positive inputs |
|---:|:---|
| 53 | 1, 8, 12, 25, 840 |
| 149 | 1, 3, 73, 924 |
| 187 | 2, 24, 92, 28560 |
| 211 | 4, 5, 104, 840 |
| 367 | 2, 60, 182 |
| 551 | 4, 24, 274 |

It follows that any (1,2,c) with six positive inputs has at least four inputs exceeding 300. No prime-support hypothesis is imposed. The smaller intervals [1,100] and [1,200] give exactly the initial cases c=53,149,187, and c=53,149,187,211,367, respectively. In combination with the [separate all-height 47-smooth theorem](../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/UnanchoredThree.md), at least two of any six inputs simultaneously exceed 300 and contain a prime at least 53 in (1+x)(1+2x).

A second calculation uses every pair 1≤a<b≤15 and every integer c>b. Exactly 25 such triples have three distinct positive inputs in [1,35]. Their complete input lists are given below. This enumeration includes imprimitive coefficient triples. For a six-input model with b≤15, at least four inputs must therefore exceed 35.

| a | b | c | All positive inputs |
|---:|---:|---:|:---|
| 1 | 2 | 53 | 1, 8, 12, 25, 840 |
| 1 | 3 | 97 | 1, 5, 31 |
| 1 | 4 | 1041 | 4, 12, 15, 259 |
| 1 | 5 | 26 | 1, 4, 24, 97, 17480760 |
| 1 | 5 | 176 | 3, 24, 34 |
| 1 | 7 | 22 | 2, 17, 23, 24 |
| 1 | 7 | 120 | 1, 7, 16 |
| 1 | 7 | 8702 | 2, 20, 24, 1242 |
| 1 | 8 | 161 | 1, 3, 19, 120 |
| 1 | 10 | 171 | 2, 8, 16, 84 |
| 1 | 10 | 351 | 1, 8, 34 |
| 1 | 11 | 316075 | 3, 15, 29, 28733, 237629 |
| 2 | 5 | 287 | 1, 24, 28 |
| 2 | 7 | 121 | 2, 8, 17, 1562 |
| 2 | 14 | 17404 | 1, 10, 12, 621 |
| 2 | 15 | 767 | 1, 8, 25, 416 |
| 2 | 15 | 171197 | 2, 19, 24, 5706 |
| 3 | 7 | 577 | 1, 8, 27 |
| 3 | 8 | 535 | 2, 6, 21, 1830 |
| 3 | 10 | 703 | 1, 8, 23 |
| 3 | 15 | 67528 | 8, 12, 24 |
| 4 | 5 | 269 | 1, 2, 13, 1656 |
| 5 | 12 | 1247 | 1, 11, 24, 7060 |
| 7 | 8 | 1270417 | 1, 12, 15 |
| 8 | 11 | 820091 | 3, 4, 6, 9319 |

## Exhausting the coefficients

Use every integer h in the stated interval. Let d_h be the squarefree kernel of (1+ah)(1+bh). The unknown coefficient satisfies 1+ch=d_h y². For each three-element subset use the common modular sieve and divide the heights by their gcd g, changing the unknown to C=gc. A split pair is solved by signed divisor enumeration. Every other new system has three distinct pair fields and the effective two-field exponent sieve applies. Coefficients are filtered by g|C and substituted in all three equations. The earlier tables are used only when they already contain the same normalized triple of height and square-class pairs.

For (1,2) through 300 there are 651,613 tested prefixes and 39,333 complete modular frontier triples. Thirty-seven are split, 686 reuse earlier exact systems, and 21,420 new nonsplit systems were solved. Additional simultaneous modulus obstructions dispose of the rest. In 39 new systems the shortest of the three quadratic periods exceeded the initial cutoff of 30,000. A larger period computation settled every one. Exactly 38,599 frontier triples admit no positive coefficient, while the degenerate coefficients 1 and 2 account for the majority of the other triples. The model with c=53 supplies four complete triples in this interval and each of the other five proper coefficients supplies just one.

Across the 105 pairs with b≤15 the frontier contains 21,451 triples. There are 12,896 distinct new nonsplit systems after sharing the same transformed equations between pairs. All are solved. For each recovered coefficient triple the independent generalized norm-cover solver then determines the complete positive integral input set. If the three coefficients have common divisor g, apply the solver to the primitive model and recover the input heights divisible by g. All 25 models have at most five inputs at every height, with nine models having three, thirteen having four and exactly three having five. Every ordinate is included in the machine-readable receipt.

Run `node verify-small-input-coefficients.mjs --all` for the full reconstruction including inherited fields and every new exponent sieve. The `--projection` mode reconstructs the candidate coefficients and every unrestricted fixed-model certificate using the saved new-field results. [Exact model and ordinate receipt](small-input-coefficients.json)
