# Four inputs supported on the first fifteen primes

Let $x$ and $c$ be positive integers, with $c>2$. Call $x$ supported if every prime divisor of $(1+x)(1+2x)$ is at most 47. The coefficients $c$ for which $(1+x)(1+2x)(1+cx)$ is square at four distinct supported inputs are exactly **53, 149, 211, and 73187**. There is no upper bound on $c$ or $x$. Each row below also gives the whole positive input set of its curve, including inputs outside the support condition.

| $c$ | Positive inputs $x$ | Corresponding positive square roots |
| ---: | --- | --- |
| 53 | 1, 8, 12, 25, 840 | 18, 255, 455, 1326, 250879 |
| 149 | 1, 3, 73, 924 | 30, 112, 10878, 485255 |
| 211 | 4, 5, 104, 840 | 195, 264, 21945, 500569 |
| 73187 | 42, 127, 850, 36592 | 105995, 550800, 9489501, 2678058705 |

Consequently any six-input curve with first two coefficients $1,2$ must have at least **three** distinct inputs $x$ for which $1+x$ or $1+2x$ has a prime factor of at least 53. Indeed, any six inputs containing four supported ones would force one of the four rows in the table. Every one of those curves has at most five positive inputs.

## Exhaustion

Rafael von Känel and Benjamin Matschke's complete positive $S$-unit table for the first fifteen primes gives all 757 supported heights. Set $z=1+2x$. The equation $1+z=2(1+x)$ gives exactly the primitive positive row $1+z$ of the source, with $z>1$ odd. The height list, its extraction and immutable source identification were recorded in the preceding anchor certificate. [Authors' complete table](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47.txt)

Write $d_h$ for the squarefree part of $(1+h)(1+2h)$. At height $h$ the target condition is exactly $1+ch=d_h y_h^2$. Enumerate every increasing four-subset of the 757 heights, intersecting the possible residues of $c$ for the 23 recorded moduli at each extension. An empty intersection eliminates all descendants of that extension. Of 10,437,225 extensions tested, 10,360,339 were rejected immediately. The recursion reached 45,319 complete four-subsets.

For each surviving subset take $g$ to be the gcd of its four heights. Write $H_i=h_i/g$ and $C=gc$. A quadratic field certificate on any three pairs $(H_i,d_{h_i})$ gives all possible $C$ on those three equations. Substitution on the four equations and the integer test $g\mid C$ recover the exact answer. The verifier checks that the selected three pairs occur in the normalized subset and reconstructs the three pair fields from their square classes.

| Decision | Four-subsets |
| --- | ---: |
| A further local modulus rules out every residual value of the original $c$ | 5,288 |
| A split pair gives a finite divisor enumeration | 70 |
| A field certificate from the previous five- and six-input calculation applies | 24,421 |
| A new three-height field certificate applies | 15,540 |
| Total | 45,319 |

The 3,006 additional field certificates use 18,304 generalized-Pell norm representatives and 14,743,093 lifting tests. The largest terminating sieve stage is 349. Each invocation uses the existing effective first-exponent bound with the cubic shortcut disabled. The field justification, including the pairwise square-class criterion for three general multipliers, is the same one used in the preceding projection. [SingleOrbitExponentBound.md](../../../../projective-grids/SingleOrbitExponentBound.md)

For a split field, let $A,B$ be the two normalized heights. Their common square class makes $AB(1+AC)(1+BC)$ a square. The difference between $(2ABC+A+B)^2$ and $4AB(1+AC)(1+BC)$ is $(A-B)^2$. The two positive factors of this difference exhaust the possibilities for $C$. The verifier enumerates every positive divisor and retests all four equations. An additional local exclusion uses the *original* heights and coefficient $c$, before dividing by the common $g$.

Exactly 41,930 four-subsets give no positive integral coefficient. Another 1,001 give only $c=1$, and 2,380 give only $c=2$. The five four-subsets of the five-mark row give $c=53$, and one four-subset each gives $c=149,211,73187$. Independent fixed-model norm covers recover all ordinates in the first table at every positive height.

## Replay and additional fixed models

Run `node verify-unanchored-four.mjs` from this directory. The driver replays all 1,248 previous and 3,006 additional three-height field certificates in memory-bounded batches, then regenerates the four-height frontier. The options `--projection` and `--fields FIRST LAST` run those parts separately. The transcript is divided into four consecutive field files and the assignment manifest. The five- and six-input verifier shares the same arithmetic helper functions.

The same fixed-model replay also checks the three additional four-input curves from the 97-smooth consecutive-neighbor calculation. These results allow arbitrary positive $x$.

| Coefficients | Positive input and positive square root |
| --- | --- |
| $4,5,269$ | (1, 90), (2, 231), (13, 3498), (1656, 4943575) |
| $1,4,5221$ | (2, 531), (35, 30456), (1304, 6808185), (1727, 10375344) |
| $1,10,1891$ | (8, 3321), (44, 40635), (188, 355509), (21869, 444733740) |
