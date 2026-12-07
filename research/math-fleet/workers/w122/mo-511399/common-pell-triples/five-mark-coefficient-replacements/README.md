# Replacing one coefficient of a five-input model

Fix any one of the twelve coefficient triples in the table, retain any two coefficients, and retain any three of its five listed inputs. Among all positive integer replacements for the deleted coefficient, exactly two **different models with distinct coefficients** occur across the entire table. Each of those two models has precisely three positive inputs at all heights. The original model always satisfies its own retained conditions.

| Original coefficients | Positive inputs used in the test | Different model with distinct coefficients |
|---|---|---|
| 1, 2, 53 | 1, 8, 12, 25, 840 | — |
| 1, 5, 26 | 1, 4, 24, 97, 17480760 | — |
| 1, 8, 28440881 | 1, 666, 609960, 3555109, 20720703 | 1, 28440881, 50555242668840 |
| 1, 10, 1407 | 1, 36, 624, 1057, 96236 | — |
| 1, 11, 316075 | 3, 15, 29, 28733, 237629 | — |
| 1, 24, 97 | 1, 3, 5, 26, 3480 | 1, 97, 17480760 |
| 3, 19, 7858099 | 8, 101, 161, 97921, 137861 | — |
| 5, 24, 3749 | 1, 7, 31, 145, 3432 | — |
| 1, 55, 276 | 4, 8, 17, 89, 4870844 | — |
| 1, 84, 10333 | 2, 11, 122, 399, 45010680 | — |
| 1, 571, 27409 | 47, 89, 189, 911, 564932600111 | — |
| 1, 119191, 1183924204 | 9932, 18704, 39729, 189881, 222743219182025507229956 | — |

Each source has \(3\binom53=30\) choices. All 360 coefficient problems are solved without an upper bound on the replacement. Some other positive roots duplicate a retained coefficient. The verifier keeps those roots in the certificates and records 28 such outcomes. The earlier isogeny-class calculations prove the listed original marks. [Eleven original five-input models](../eleven-five-mark-classes/README.md) · [Sadowski specialization at t=9932](../sadowski-9932-all-charts/README.md)

The two new coefficient charts have the following complete lists of positive inputs and positive square roots.

| Coefficients | All \((x,y)\) |
|---|---|
| 1, 97, 17480760 | (1, 58534), (5, 504846), (26, 5564259) |
| 1, 28440881, 50555242668840 | (1, 53625286782), (609960, 18063712477683367561), (20720703, 3576525793640760103264) |

We also allow every three of four listed inputs on the following three sources and fix any two coefficients. For each of these 36 choices the deleted coefficient itself is the only positive integer root.

| Coefficients | Four inputs |
|---|---|
| 1, 26, 5045 | 1, 4, 193, 1260 |
| 1, 10, 18501 | 1, 4, 168, 1849 |
| 1, 9, 124 | 1, 5, 40, 157921 |

## Reduction to generalized Pell equations

Write \(a,b\) for the fixed coefficients, \(c\) for the replacement, and \(h_i\) for the three retained inputs. Set \(d_i=\operatorname{sf}((1+ah_i)(1+bh_i))\), the positive squarefree part. The condition is exactly
\[
1+h_i c=d_i y_i^2\qquad (i=1,2,3).
\]
The published source supplies one solution \(c_0\). The verifier factors \(1+h_i c_0\) over the integers and checks independently that its squarefree part also gives a square after dividing the fixed two-factor product.

Set \(g=\gcd(h_1,h_2,h_3)\), \(H_i=h_i/g\) and \(C=gc\). A solution with \(c>0\) corresponds to a positive integral \(C\) with \(g\mid C\). For a pair \(u=H_i,v=H_j\),
\[
(2uvC+u+v)^2-4uvd_i d_j(y_i y_j)^2=(u-v)^2.
\]
The radical is the squarefree part of \(uvd_id_j\). When it equals one, writing the left side as a difference of squares gives a finite divisor search over \((u-v)^2\). All three original equations are checked at every candidate. There are thirteen such systems in the combined set of 396.

The other 383 systems use the complete balanced norm-orbit enumeration and the general two-field index bound in the original Pell implementation. Distinct nontrivial pair fields allow the general logarithmic index bound. Each exponent sieve uses the square classes of all three equations; the terminal modular and direct tests at the surviving exponents are exact. The index bound depends on the two distinct fields and height sizes and allows arbitrary positive squarefree multipliers \(d_i\). The shipped verifier uses its general bound. [Single-orbit exponent sieve](../../projective-grids/single-orbit-exponent-sieve.mjs) · [Balanced orbit construction](../../projective-grids/balanced-pell-orbits.mjs)

The Sadowski specialization requires 24-digit input heights. Its retained heights, fields and norms use exact integers throughout. For each of the 30 choices the certificate specifies the first pair for the complete orbit sieve. Two selected first fields have continued-fraction periods 530342 and 651642. Five systems use all admissible primes up to 200000, a stage bound of 1300, and a residue allocation cap of 250000. All 30 close with the deleted coefficient alone.

After enforcing divisibility by \(g\) and distinctness from both retained coefficients, the two proper replacements above remain. For each, the original fixed-curve norm-cover verifier solves every local square class for the input variable. The two initial runs and a clean reloading of all production modules agreed, including orbit counts, index bounds and the exact ordinates. [Fixed-curve all-height verifier](../../sadowski-special-fibers/verify_generic_norm_cover.mjs)

## Reproduction

~~~sh
node verify.mjs
~~~

The verifier builds the 396 targets from the named data, checks the source products, recomputes every coefficient proof, and runs complete fixed-fiber searches on both positive transitions. The program body ran in cloud V8. Native Node file loading awaits a native runtime.
