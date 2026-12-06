# All positive inputs on nine further square-first curves

For each triple of positive coefficients below, the second column is the complete set of positive integers \(x\) for which \((1+ax)(1+bx)(1+cx)\) is a square. The recent [affirmative sweep](../square-first-coefficients/AffirmativeSweeps.md) records the source of the positive inputs. This computation excludes every other input on these nine curves.

| Coefficients \((a,b,c)\) | All positive inputs | Square classes | Pell sequences | Lift prime tests |
|---|---|---:|---:|---:|
| 2, 11, 802001 | 4, 12, 36454, 39480 | 8 | 16 | 3,610 |
| 3, 4, 216319 | 1, 8, 2408, 18026 | 24 | 24 | 2,878 |
| 1, 4, 731089 | 15, 35, 191, 182771 | 16 | 19 | 2,858 |
| 1, 5, 2372741 | 3, 355, 54288, 474547 | 4 | 6 | 3,037 |
| 3, 16, 17073811 | 8, 16, 251, 355704 | 16 | 32 | 5,209 |
| 4, 17, 11571037 | 6, 12, 315, 170162 | 16 | 26 | 5,204 |
| 4, 21, 1398037 | 2, 3, 6, 16643 | 32 | 67 | 5,840 |
| 5, 16, 131461 | 3, 5, 1643, 12600 | 8 | 20 | 3,740 |
| 8, 11, 820091 | 3, 4, 6, 9319 | 16 | 28 | 4,611 |

For the first two curves, the [reverse calculation](../square-first-coefficients/FiveCoefficientCovers.md) also classifies every positive third coefficient that preserves the three specified square-first inputs.

## General first coefficient

For a square class \(1+a_i x=d_i y_i^2\), the product of the squarefree parts is a square, so \(d_3=d_1d_2/\gcd(d_1,d_2)^2\). If a prime divides two of the three factors, it divides their coefficient difference. Thus all possible squarefree parts occur among the divisors of the corresponding coefficient differences.

Set \(\ell=\gcd(2,a+b)\) and write
\[
 U=(2abx+a+b)/\ell,\quad D=ab d_3,\quad K=(b-a)/\ell,\quad
 V=(2/\ell)\sqrt{(1+ax)(1+bx)/d_3}.
\]
Then \(U^2-DV^2=K^2\), with \(U,V\) nonnegative integers. The square classes and common local residue tests give 140 cases. In the two split cases, enumerate positive divisor pairs of \(K^2\). Otherwise the [generalized Pell enumeration](../projective-grids/balanced-pell-orbits.mjs) gives the reduced seeds \(K\le u+v\sqrt D<K\epsilon\), as in [the second changing-curve proof](ChangingN2.md).

For the height bound, set \(P=abc,\ S=ab+ac+bc,\ T=a+b+c\). Substitution of \(X=9Px+3S,\ Y=27Py\) gives \(Y^2=X^3+AX+B\), where
\[
 A=81PT-27S^2,\qquad B=729P^2-243PST+54S^3.
\]
On every row \(0<\Delta=-4A^3-27B^2<10^{55}\) and \(|A|<10^{19}\), as checked in the replay. The constants in [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2) satisfy \(c_1<10^{37}\) and \(c_2<10^{44}\). Their bound \(5\cdot10^{64}c_1\log(c_1)(c_1+\log c_2)<10^{145}\) bounds \(\log\max(|X|,|Y|)\). Here \(U+V\sqrt D\le2U<X\) and \(\epsilon>e\), so every nonnegative Pell index is below \(10^{145}\).

Of 238 Pell sequences, 63 survive the initial congruences modulo the index modulus 720720. On each survivor 80 lifts using the listed test primes preserve only the original signed index representatives, whose absolute values are at most five. The resulting index modulus has 173 digits. On the class \((1,5,5)\) of \((3,4,216319)\), the extra test prime 65183 eliminates the index residues 360359 and 360361. Reconstruction checks the original integer products and returns the table, together with \(x=0,y=1\) for each curve.

~~~sh
node complete-square-first-nine.mjs
~~~

[Certificates](square-first-nine-certificates.json) · [Shared verifier](changing-fiber-verify.mjs)
