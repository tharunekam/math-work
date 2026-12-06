# Exact obstruction to keeping every surviving label in two sheets

The three-sheet phase interval guarantees a large Sidon extension of any old prefix by restricting new sums modulo \(3v\). A two-sheet variant has one binary decision per surviving modular label and an exact consistency test.

Let \(P\) be the finite old prefix, and let \(r_1,\ldots,r_n\) be distinct ordinary representatives of a modular Sidon set in \(\mathbb Z/v\mathbb Z\), after deleting endpoints for any old positive differences. In two sheets assign
\[
 b_i=M+r_i+v t_i,\qquad t_i\in\{0,1\}.
\]
Requiring the residues of \(P+B\) to avoid the residues of \(B+B\) modulo \(2v\) is equivalent to consistency of the following affine system over \(\mathbb F_2\).

For each \(a\in P\) and \(i\), look up \(a-M+r_i\bmod v\) in the table of unordered base pair sums, including doubles. When there is a match, choose its unique pair \(j,k\) and impose
\[
 t_i+t_j+t_k =
 1+\frac{a-M+r_i-r_j-r_k}{v}\pmod 2.
\]
When no pair matches, the congruence is already excluded modulo \(v\). The division in the formula is exact. The opposite parity is the unique forbidden choice, since its sum with the displayed quotient gives zero modulo two. If indices coincide their coefficients cancel in pairs. Shifts \(M\) differing by \(v\) are equivalent, since complementing every bit gives the same new residues modulo \(2v\). Thus testing every \(M\bmod v\) exhausts this modular certificate for the fixed ruler labels.

TwoSheetSigns.py builds the same CRT rulers as PhaseLiftExample.py with the least primitive root. For each old positive difference \(h\), it removes the endpoint \(r\) with \(r-h\bmod v\) also in the original ruler, if present. It checks the resulting systems for all shifts:

| Old prefix | Prime \(q\) | \(v=q(q-1)\) | Surviving labels | Shifts admitting all labels |
| --- | ---: | ---: | ---: | ---: |
| 1, 2, 4 | 31 | 930 | 27 | 197 |
| 1, 2, 4, 8, 16 | 71 | 4,970 | 61 | 0 |

At every favorable shift the replay constructs a bit assignment and compares the two modular sumsets directly. At each unfavorable shift it records the equations used in elimination and confirms their bitwise sum has zero coefficients and right-hand side one. Both old prefixes are Sidon. The second line therefore rules out universally assigning a sheet to every label of this particular endpoint-deleted ruler by choosing a translation. Keeping fewer labels, changing the ruler or exclusions, or separating sums only over the ordinary integers are still possible.

For a favorable instance the modular test is sufficient for the old-plus-new versus new-plus-new condition. A full infinite construction would also need a uniform early-prefix bound and sufficiently many successful instances. In particular, a translation by a multiple of \(2v\) can separate the old and new positions but can leave a gap of order \(v\).
