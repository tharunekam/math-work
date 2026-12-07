# Every third coefficient for a pair containing 47

Let $r$ be a positive integer with $r\le64$ and $r\ne47$. Let $c$ be a positive integer distinct from $r$ and $47$. If
$$
(1+rx)(1+47x)(1+cx)
$$
is square at six distinct positive integers $x$, then at least one of the corresponding reduced rational numbers
$$
z_x=\frac{A(1+Bx)}{B-A},\qquad
1+z_x=\frac{B(1+Ax)}{B-A},
\qquad A=\min(r,47),\quad B=\max(r,47),
$$
has a prime factor at least $53$ in its numerator or denominator.

The third coefficient and all six input heights are unrestricted. The coefficient $c$ may occupy any position in the ordered triple.

## Complete possible input heights

Write $P=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47\}$. For $r=53,59,61$, its prime appears in the reduced numerator of $1+z_x$ because $\gcd(r,B-A)=1$. Thus these three partners satisfy the claimed conclusion immediately.

For each of the other sixty partners, $A,B$ and $B-A$ are supported on $P$. The two rational numbers in the statement are $P$-units exactly when both positive integers $1+Ax$ and $1+Bx$ are supported on $P$.

The complete author list of $839,638$ positive primitive fifteen-prime solutions of $u+v=w$ therefore supplies every possible height. If $z_x=p/q$ is reduced, then $q\mid B-A$ and
$$
x=\frac{p(B-A)/q-A}{AB}.
$$
The source reconstruction enumerates both positive orientations of every author row, retains positive integral heights and removes duplicates. The resulting sixty complete lists contain $3,687$ height rows. The largest height is $1,085,890,409,867$.

The source is Rafael von Känel and Benjamin Matschke's 2014 complete table, distributed under Creative Commons 3.0 BY-NC. Its exact pinned Git blob and normalized source checksum are retained in the certificate and checked by the replay entrypoint. [Author source](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47.txt)

## Cover of every six-input configuration

For each height $h$, define
$$
d_h=\operatorname{sf}((1+Ah)(1+Bh)).
$$
The simultaneous square conditions are $1+hc=d_h y_h^2$. A complete recursive residue sieve over the twenty-three recorded moduli leaves $3,787$ six-element subsets. It performs $1,818,708$ branch tests and rejects $1,782,273$ branches immediately.

For a surviving subset put $g=\gcd(h_1,\ldots,h_6)$, $t_i=h_i/g$ and $C=gc$. Then $C$ is a positive integer satisfying
$$
1+t_iC=d_{h_i}y_i^2
$$
for every $i$, with $g\mid C$. The complete cover selects $150$ three-input systems. Each has three distinct classes $[t_i d_{h_i}]$ and hence three distinct nonsplit pair fields.

The production balanced Pell enumerator and first-exponent sieve close every selected system at all heights with the Matveev bound and the cubic-bound option disabled. The exact exponent bound and norm representative argument are documented in the existing proof. [Exponent bound](../../../../projective-grids/SingleOrbitExponentBound.md) [Norm cover](../../../../projective-grids/NineUnrestrictedFibers.md) The largest fundamental continued-fraction period used is $13,316$. The complete calculations enumerate $858$ generalized norm orbits and perform $4,579,982$ residue tests. The largest final lifting stage is $379$.

Each resulting coefficient is checked against all six equations and the divisibility $g\mid C$. The complete outcomes for the original coefficient $c=C/g$ are as follows.

| Entire surviving positive coefficient list | Six-element subsets |
| --- | ---: |
| $\{A\}$ | 554 |
| $\{B\}$ | 2,433 |
| Empty | 800 |

The rows sum to $3,787$. Every surviving coefficient repeats one of the prescribed two coefficients, which proves the statement for three distinct coefficients.

## Verification

The sixty complete source-derived pools, every surviving six-set, complete cover, all $150$ norm receipts and every final coefficient list are preserved in [pair-47-certificate.json](pair-47-certificate.json).

The standalone checker reconstructs all modular masks with BigInt arithmetic, re-enumerates every six-set, verifies exact cover containment, recomputes every selected quadratic field and replays every norm calculation. It then checks every original integer square identity for the surviving duplicate coefficients. [verify-pair-47.mjs](verify-pair-47.mjs)

The source-and-arithmetic entrypoint checks the author Git blob, all source identities and prime support, and independently reconstructs all sixty complete height pools before invoking the arithmetic verifier. A local copy of the pinned author source can be supplied with its source option. [replay-pair-47.py](replay-pair-47.py)

The primary calculation and fresh replay of the shipped arithmetic verifier were completed in V8. The Node and Python command-line entrypoints await restoration of the native environment.
