# All square inputs on the first resonant fiber

For \(h=3,\ T=19\) in ResonantSquareHeight.md, the coefficients are \(40,71,28\,922\,671\). There are exactly four positive integers \(x\) for which \((1+40x)(1+71x)(1+28\,922\,671x)\) is square.

| \(x\) | Positive square root |
|---:|---:|
| 9 | 7,755,040 |
| 2,544 | 36,775,396,625 |
| 10,184 | 294,548,481,465 |
| 16,646,440,800 | 615,545,916,661,732,047,199 |

This is an unrestricted fixed-fiber determination. The earlier resonant search checked all inputs through five million and the first-product-square sector much further. Here the four known marks exhaust every square class at every positive input.

Write \(1+a_i x=d_i y_i^2\) with positive squarefree \(d_i\); the product of the \(d_i\) is square. Any odd occurrence of a prime must recur in a second coordinate, so it divides the difference of those two coefficients. The original square-class support and local congruence calculations leave precisely the four triples in the following table. The last column records the actual result of the unrestricted norm-orbit algorithm.

| \(d_1,d_2,d_3\) | Closing calculation | Positive inputs |
|---|---|---:|
| \(1,1,1\) | 27 paired orbits, maximum index bound 25 | 2,544 and 16,646,440,800 |
| \(1,10,10\) | 171 paired orbits, maximum index bound 24 | 9 |
| \(407361,289226,117819392586\) | 9 single norm orbits, stage 13, 1,963 modular tests | none |
| \(407361,723065,294548481465\) | 3 single norm orbits, stage 347, 47,937 modular tests | 10,184 |

For each coefficient pair \(a,b\), the identity
\[
 (2abx+a+b)^2-4ab(1+ax)(1+bx)=(a-b)^2
\]
puts every solution on a generalized Pell orbit. The paired method uses CompleteThreeFibers.md; the single-orbit calculation in SingleOrbitExponentBound.md applies its explicit linear-form bound and exhausts the exponent congruences. The canonical checker rejects if its remaining exponent classes have not been proved empty or reduced to exact tested indices. Every positive output undergoes a final integer square-root check on the original cubic. This calculation uses the previously established unrestricted algorithms for fixed positive coefficients and imposes no hypothesis concerning the specialized Mordell–Weil rank or the arithmetic size of \(x\).

Run verify-resonant-first-complete.mjs. It imports the existing genericCover verbatim, recomputes the entire certificate and compares the output with resonant-first-complete.json. The original Pell cover sources and their proofs are in projective-grids and sadowski-special-fibers, present at immutable commit 1cf93806008988e07bf6804215389b39baaa579e. W122 developed the fixed-fiber covering algorithms. W100 supplied this resonant fiber and the complete execution and verification.
