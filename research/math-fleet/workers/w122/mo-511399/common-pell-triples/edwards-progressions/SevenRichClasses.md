# Complete positive models on seven Edwards quotient isogeny classes

The six parameters in the first six rows have five positive integral Edwards indices in the inverse-index census. None of their rational isogeny classes contains a primitive positive integral coefficient triple with even one positive integral input. The final parameter came from the positive-search control (3,4,5779). Its rational isogeny class contains exactly two positive marked primitive triples. These results include every rational origin and every possible input height.

| Edwards parameter | Monic roots p, q | Rank | Positive primitive triples and inputs |
|---|---|---:|---|
| 67/3267 | 201, 9801 | 2 | None |
| 37/8112 | 111, 24336 | 2 | None |
| 59/9075 | 177, 27225 | 3 | None |
| 101/21675 | 303, 65025 | 3 | None |
| 97/22707 | 291, 68121 | 3 | None |
| 113/23409 | 113, 23409 | 2 | None |
| 5779/23104 | 5779, 23104 | 2 | (3,4,5779) at 1,481 and (1155,1444,5779) at 1 |

For the last row the ordinates are respectively 340, 2779700 and 98260. In each row the third root is zero, and the table gives the equation Y²=X(X−p)(X−q). The projective scaling from the normalized Edwards quotient uses the squarefree part s of the denominator b of d=n/b. Its two nonzero roots are ns and bs, where bs is a square. Explicit ordinary affine generators appear in the receipt, including their signs.

## A full rational basis in each row

The local descent, height convention and logarithm normalization are described in [the preceding six-index calculation](FullClass149-28749.md). Here are the ingredients needed to reproduce their application to these seven distinct curves.

* Apply the full split Kummer map using the square classes of X and X−p. At their zeros use the product of the two root differences. Global odd places outside 2pq(q−p) have even valuations. The quadratic classes at each supported place are obtained from local square tests. A rational abscissa giving a locally square ordinate supplies a point over that completion. Local image dimensions are two at odd primes, three at 2 and one at infinity. The independent local witnesses in the receipt attain each dimension, so the joint annihilator gives a rigorous upper bound. The supplied rational points and rational two-torsion attain the dimension in every row. This determines the rank and proves 2-saturation.
* Every point of height at most 1/2 would give X(2P)=N/D²>q with N≤55[K/(1−p/q)²]^(1/3), after upward rounding, where K=4[pq(q−p)/gcd(p,q)]². This is the duplication and gcd bound in the preceding paper. Enumerate integer squares N=u², N−qD²=v² by factoring qD²=(u−v)(u+v), and check coprimality and the third square. Four further exact duplications prove every surviving X(2P) has canonical height greater than 2. The smallest certified lower endpoint is 2.347, so the global strict lower bound 1/2 applies on each curve.
* Five exact duplications of the generators and their sums enclose the full Gram matrix. Use the universal errors −470 and +65 from the catalog duplication estimate. The integral midpoint matrix with scale 2000 and its maximum row error give rigorous lower eigenvalue and determinant upper bounds by exact principal minors. Across all seven cases the lower eigenvalue exceeds 0.463 or the stated sharper row value. Balls of radius √(1/2)/2 in the full Mordell–Weil lattice are disjoint. Their volumes are π(1/2)/4 at rank two and π(1/2)^(3/2)/6 at rank three. The regulator and π>3 yield the conservative index ceilings 4, 5, 17, 26, 23, 4, 5 in row order. The source computes each bound with integer arithmetic.
* For every remaining possible odd index prime a complete matrix of reduction tests has rank equal to the rank of the curve. At each auxiliary good prime the index prime occurs exactly once in the group order, and the induced cyclic projection is computed with ordinary group operations. There are 78 certified independent rows across all models. The gcd of the recorded good point counts is four on each model. Rational torsion is exactly the full two-torsion. Together the calculations give the complete rational Mordell–Weil groups.

## Origin and isogeny enumeration

A positive primitive chart forces X/g=N/D in lowest terms, where g=gcd(p,q). With p′=p/g and q′=q/g one has N>2q′D and q′(q′−p′)D²<p′N. These inequalities imply h(X)<2 log X in the eligible range, using the same height comparison as the preceding paper. The catalog estimate gives canonical height less than log X+11.

Use the real elliptic logarithms of doubled generators and the real period in the Stroeker–Tzanakis version of David’s bound. Here q≤68121, the short coefficient and j heights are below 100, and 4 times every generator height is less than 14. The compatible period-ratio bound from the AGM is less than 4 on every row. Every choice Aᵢ=1000, E=e is admissible with at most three free generators. Its constant is below 10^125. If M≥10^400, the lower height bound 0.463M² exceeds the resulting bound from the Appendix, exactly as in the preceding paper. The same normalization applies to both ranks and to either real component after doubling. This gives the initial box. The full period for dX/(2Y) is bounded below by 10^−3 in each row.

The directed Carlson intervals use 1390 decimal places for rank two and 1800 for rank three. For rank two the first lattice uses (log10 C,log10 H)=(1240,400), and for rank three it uses (1640,400). Every row uses (20,4) for its second lattice. The unimodular matrix and the exact principal minors of every Gram matrix give the lower normalized distance H/C for any nonzero vector in the corresponding box. The estimate X≤q+(2000C/H)² and the height intervals reduce the final coefficient caps to 15, 10, 13, 9, 9, 10, 9. The receipt gives all floor weights, signed angles, certified periods and lattice matrices.

We evaluated all 17,806 signed words up to overall negation and 71,217 finite translations by the four rational 2-torsion points. Eight abscissas across the seven models survived the two origin inequalities. At each reduced N/D the first positive factor k satisfies N−p′Dk | N(N−p′D). Complete certified factorizations gave 17,421 positive divisors, and 19 first-factor quotients survived. All three factor integrality and square tests yielded precisely the three mark/ordinate pairs displayed above.

Each 2-isogeny neighbor is nonsplit, as none of the three products of root differences at a root is a rational square. Such a neighbor has a unique rational 2-kernel. The rational cyclic degree list permits only the potential odd prime 3 from a full-split vertex, by the induced 4l cyclic isogeny argument. Independently counted Frobenius discriminants at the good primes listed in the receipt are nonsquares mod 3, so the original vertex is the only full-split vertex in the rational isogeny class.

Run `node verify-seven-rich-complete.mjs`, optionally supplying a zero-based row index from 0 through 6. The file recomputes each global descent, all small-height candidates, the full set of good reduction tests, the directed Carlson and lattice bounds, and the exhaustive coordinate/origin enumeration. The source and companion numerical data form a single replay. [Stroeker–Tzanakis, appendix](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf).
