# Five inputs over the first fourteen primes

Let \(P=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43\}\). Consider a primitive triple of distinct positive coefficients with maximum at most \(10^{12}\). Choose two coefficients \(a<b\). If five distinct positive integer inputs make the three-factor product square and give \(P\)-units
\[
\frac{a(1+bx)}{b-a},\qquad
\frac{b(1+ax)}{b-a}
\]
at all five inputs, then the coefficient triple is \((1,2,53)\), the chosen pair is \((1,2)\), and the inputs are \(1,8,12,25,840\).

The input heights range over all positive integers subject to the displayed prime-support condition. The third coefficient can occupy any position in the ordered triple.

## Complete finite source

The complete first-fourteen-prime S-unit table of Rafael von Känel and Benjamin Matschke has \(412,791\) positive primitive triples. Their data page states completeness through the first sixteen primes. [Author data page](https://bmatschke.github.io/solving-classical-diophantine-equations/)

The source is pinned to commit `97034f286c52b8e64f82bf00816a561aa01e26cd` in `bmatschke/solving-classical-diophantine-equations`. The normalized two-column table is included in compressed form. Its uncompressed SHA256 is `fab0dd53450f5abc85296eba9752c5ecb719c33897b22f2d13ca23759b7e0775`. The source data are attributed to Rafael von Känel and Benjamin Matschke and distributed by them under CC BY-NC.

The divisor calculation produces \(1,065,759\) primitive first pairs with \(1,487,986\) distinct height rows. Exactly \(24,005\) first pairs have at least five heights, including \(5,947\) pairs with exactly five.

For each pair write the two coefficients as \(gA,gB\), and retain every possible \(g\) dividing at least five of its heights. The bound \(gB\le10^{12}\) is inclusive. Each height becomes an input \(t=h/g\), and its squarefree multiplier \(d\) gives
\[
1+ct=d y^2.
\]
All positive \(y\) are enumerated through their exact congruence classes modulo \(t\), with the upper bound obtained from \(c\le10^{12}\).

## Complete coefficient scan

At each coefficient pair, order the height rows by their progression lengths. Any solution with at least five marks has an earliest true row among the first \(m-4\) rows. Every progression of every such row is traversed. The later rows decide whether five marks occur.

Two optimizations preserve this coverage. First, increasing \(y\) by \(t\) changes \(c\) by the exact amount \(2dy+dt\). Second, for each of the moduli
\[
72,5,7,11,13,17,19,23,29,31
\]
the program counts the remaining distinct rows satisfying \(1+t_i c\in d_i(\mathbb Z/M\mathbb Z)^2\). Fewer than five survivors rules out that anchor. A row is removed only after all its progression intervals have been visited.

A separate direct scanner and the optimized scanner agreed on all outputs of \(92\) selected regions, including large source heights. An independent arithmetic review checked the recurrence and earliest-anchor coverage.

| Exact computation | Count |
|---|---:|
| Coefficient regions | 36,610 |
| Retained height rows | 422,247 |
| Progression terms | 816,564,923 |
| Terms passing the congruence counts | 116,920,596 |
| Primitive terms after that filter | 107,944,576 |
| Five-input coefficient models | 1 |

The recovered positive control has the following original square roots.

| Input | Square root of \((1+x)(1+2x)(1+53x)\) |
|---|---:|
| 1 | 18 |
| 8 | 255 |
| 12 | 455 |
| 25 | 1326 |
| 840 | 250879 |

The result includes first-pair pools with exactly five heights. Earlier experimental five-input runs that retained only pools with at least six heights had that additional restriction. The present scan includes all \(24,005\) eligible pools and all positions of the third coefficient.

Run `python3 replay-fourteen.py` to reconstruct the source and all progressions, repeat the complete scan, verify the positive control, and compare the exact counters. The source, programs and arithmetic receipt are included with this note.
