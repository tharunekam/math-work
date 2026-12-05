# Seven additional complete four-input curves

Each row gives every positive integer \(x\) for which \((1+ax)(1+bx)(1+cx)\) is square. The rank is that of the corresponding elliptic curve. The last column gives the exponent \(e\) in the proven cutoff \(x\le10^e\). The original six-input problem remains open.

| Coefficients | Positive inputs | Rank | Exponent |
|---|---|---:|---:|
| 2, 3, 1199 | 1, 40, 199, 3960 | 3 | 388 |
| 1, 24, 2047 | 1, 92, 3480, 5588 | 4 | 606 |
| 1, 7, 69168 | 1, 120, 1921, 9880 | 4 | 606 |
| 7, 8, 28799 | 1, 120, 514, 107880 | 3 | 388 |
| 1, 13, 266 | 5, 48, 191, 3173 | 4 | 606 |
| 3, 29, 237629 | 1, 11, 2731, 316075 | 4 | 606 |
| 1, 2, 1217711 | 4, 220, 1104, 608854 | 5 | 876 |

Each of the seven curves lies outside the earlier 381-model census, the prescribed-height rank inputs and the 16,032-model wide scan. A previous bounded coefficient replacement had included the four marks on \((1,24,2047)\).

## Positive construction

The first coefficient-class expansion started from 78 four- or five-input curves, 388 pairs of prescribed inputs and 1,423 distinct pair/class incidences. It supplied 25,008 relevant coefficient incidences through \(10^{80}\). An exact square-class join against 686 test heights gave 544 marked cells. The 187 distinct normalized triples included 48 outside the initial reference catalog. Projecting each of the 48 to \(10^{1000}\) used 362,448 norm candidates and revealed a fourth input on \((2,3,1199)\) and \((1,24,2047)\).

Repeating the construction with those 48 curves used 137 prescribed-height pairs, 431 pair/class incidences, 14,392 coefficient incidences through \(10^{120}\) and 2,128 test heights. Its 228 marked cells gave 112 distinct triples. The 18 additional coefficient triples required 113,712 norm candidates through \(10^{1000}\), yielding four inputs on \((1,7,69168)\) and \((7,8,28799)\).

For a complementary construction, take any three marked inputs \(x_1,x_2,x_3\) and use their primitive ratio as a new coefficient triple. Testing each original coefficient in that model before projection preserves exact witnesses whenever its three factors multiply to a square. There were 755 fresh model triples from 462 sources. Full Pell projections through \(10^{240}\) used 488,757 norm candidates. Four models had four positive inputs in this range. One belonged to an earlier complete list and the other three appear in the table.

The signed generator ball of radius 15, including all rational 2-torsion, supplied 9,983 rational abscissae on \((2,3,1199)\) and 78,083 on \((1,24,2047)\). Applying the existing indexed rational-origin search on both real orientations returned only their original multicandidate normalizations.

## Rational translations when transposing

For a source triple of inputs \(x_i\), take a rational origin \(p/q\) in lowest terms with \(q>0\) and \(p<q\min_i x_i\). Then
\[
 D=\gcd_i(qx_i-p),\quad c_i=(qx_i-p)/D,\quad
 n_a=\frac{aD}{q+ap},\quad
 1+c_i n_a=\frac{q(1+ax_i)}{q+ap}.
\]
A positive integral \(n_a\) implies \((q+ap)/\gcd(q,a)\mid D\). Set \(g=\gcd(q,a)\), \(q'=q/g\), \(a'=a/g\) and \(d=q'+a'p\). Since \(d\mid qx_i-p\) and \(\gcd(d,q')=1\), reducing \(a'(qx_i-p)\) modulo \(d\) gives \(d\mid1+a x_i\) for every \(i\). Thus \(q+ap\mid a\gcd_i(1+a x_i)\). For two distinct rows \(a,b\), enumerate these two positive divisor lists and solve the linear equations for \(p,q\). This is exhaustive for rational origins keeping at least two of the specified positive rows as integral marks. The test \(q(q+ap)\prod_i(1+a x_i)\in\mathbb Z^2\) enforces the square condition exactly.

Across 628 source models and 961 triples of inputs, the unrestricted rational-origin procedure yielded 91 successful charts and 85 distinct normalized targets. One genuinely shifted chart took \((a,b,c)=(1,91,729)\), the inputs \((7,447,59492231)\), and \(p/q=1/63\) to \((5,320,42591029)\) with inputs 52 and 81. This finite rational-chart enumeration uses the three coefficients of each source as the row catalog. The result does not assert exhaustive positive input sets on the other target curves.

## Verification

The file `additional-seven.json.gz` contains the full PARI rank intervals and rational generators, interval/lattice certificates, and complete integer projection for each curve. Reuse `verify_dual_certificates.py` in this directory with the same FLINT and generalized-Pell setup as `CompleteNeighborhoods.md`. An independent replay using exact continued-fraction norm tests and fresh FLINT intervals verified all 21,610 final norm candidates. `TransposeMarks.lean` separately verifies positive order and all 28 square identities with no axioms in Lean 4.33.1.

The file `transpose-trace.json.gz` holds the source/target sets, finite projection ledgers and signed-ball outputs as a JSON map from filenames to their original text. `rational_transpose.py` reads the included source file and derives the rational-origin ledgers.

```sh
python verify_dual_certificates.py additional-seven.json.gz
lean TransposeMarks.lean
python rational_transpose.py rational-transpose-src.json
```
