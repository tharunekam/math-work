# An arbitrary third coefficient over the first ten primes

Let \(a<b\) be any two coefficients of a triple of distinct positive integers, and let \(c\) be its third coefficient. If six distinct positive integers \(x\) make
\[
(1+ax)(1+bx)(1+cx)
\]
a square, then at least one of the twelve reduced rational numbers
\[
z_x=\frac{a(1+bx)}{b-a},\qquad
1+z_x=\frac{b(1+ax)}{b-a}
\]
has a prime divisor at least \(31\) in its numerator or denominator.

This holds for each choice of the two coefficients. All three coefficient sizes, the position of the third coefficient, and the six input heights are unrestricted.

## Complete source and reduction

Rafael von Känel and Benjamin Matschke give the complete positive primitive solution list of \(u+v=w\) supported on the first ten primes. It has \(20,015\) symmetry-normalized triples. Their data page explicitly includes all solutions supported on the first sixteen primes. The archived ten-prime source is a normalized subset of their pinned source data. [Author data page](https://bmatschke.github.io/solving-classical-diophantine-equations/)

The source derives from commit `97034f286c52b8e64f82bf00816a561aa01e26cd` of the authors' repository. Its canonical two-column form has SHA256 `49fa679a64af81a8179d199a9ed56f4f23b23b0485ce1247f756c130b87dc9ef`. Each row is independently checked for positivity, coprimality and prime support. Attribution for the mathematical source data is Rafael von Känel and Benjamin Matschke, distributed by them under CC BY-NC.

The divisor argument in [EveryThirdCoefficient.md](EveryThirdCoefficient.md) converts every source destination into a primitive first pair \((A,B)\) and a positive height \(h\). It gives exactly \(92,999\) pairs and \(138,366\) distinct height rows. Exactly \(2,110\) pairs have at least six heights.

For six selected heights write
\[
g=\gcd(h_1,\ldots,h_6),\quad t_i=h_i/g,\quad
d_i=\operatorname{sf}\bigl((1+Ah_i)(1+Bh_i)\bigr).
\]
An actual coefficient pair has \(a=\gamma A,b=\gamma B\) and \(h_i=\gamma x_i\), where \(\gamma=\gcd(a,b)\). Hence \(\gamma\mid g\), and the positive integer
\[
C=\frac{g}{\gamma}c
\]
must satisfy all six equations
\[
1+t_iC=d_i y_i^2.
\]

## Every surviving six-set

The existing simultaneous residue sieve leaves exactly \(170,182\) six-sets. The divisibility groups total \(2,846\). Its recursive traversal makes \(6,206,732\) branch tests and closes \(5,779,481\) branches immediately.

The new bounded-memory incidence table chooses \(2,006\) three-height systems covering every remaining six-set. It contains \(19,754\) distinct admissible triples and \(3,388,872\) incidence entries. Membership and complete coverage are checked again independently. Each chosen system has three distinct square classes \([t_i d_i]\), and therefore three distinct nonsplit pair fields.

The original balanced generalized-Pell enumerator and first-exponent sieve close every selected system. They use the actual squarefree pair fields and the existing Matveev bound. The verifier recomputes all square classes with integer arithmetic, including fields exceeding the safe floating-point integer range.

Across all systems the exact sieve makes 53,649,392 residue tests. The largest terminal stage is 397, and the largest complete first-field list has 165 norm representatives. Every displayed solution is then tested against the remaining three equations of every covered six-set.

| Entire surviving positive \(C\)-list | Six-sets |
|---|---:|
| \(\{gA\}\) | 57,397 |
| \(\{gB\}\) | 112,163 |
| Empty | 622 |

The rows sum to \(170,182\). In the first two rows the original third coefficient equals \(a\) or \(b\), contradicting distinctness. This proves the stated conclusion.

## Executable verification

Run `python3 replay-ten.py`. It reconstructs the complete source, all primitive first-pair pools, every local six-set, and the full incidence cover. It then replays all \(2,006\) chosen generalized-Pell systems through the unchanged production arithmetic modules and checks every resulting six-set directly.

The certificate fixes each chosen field order. Field-selection heuristics are unnecessary for verification. The replay compares the complete sieve receipts, including bounds, moduli, complete norm-orbit counts, surviving indices and solution lists.

The primary calculation has closed all \(2,006\) systems. The independent native comparison matched \(839\) complete receipts at this checkpoint. The independent final six-set validation checked all \(170,182\) cases and produced the table above. The original source generation, compact cover and formatted streaming first-pair implementation were also run through their native entrypoints.
