# Four marked-group polynomial abscissas at each odd h from 3 to 19

For every fixed odd \(3\le h\le19\), the only polynomial abscissas in the rational span of the marked sections modulo torsion of ResonantSquareHeight.md are
\[
 0,\quad H=h^2,\quad V=gu_{j+1},\quad R=gw/(HE),\quad U=gu_j.
\]
Accordingly the saturation of the three marked generators on every sufficiently large eligible integer fiber has exactly those four positive integral inputs. Any fifth positive integral input requires an independent rational point. This last implication is proved in ResonantSaturatedFibers.md. The full rational Mordell–Weil rank of a specialized fiber may exceed three.

At \(h=3\) even the unrestricted polynomial classification is already proved in ResonantH3AllPolynomialSections.md. For each of the other fixed heights, ResonantGenericRankAndCharts.md proves that a nonconstant polynomial abscissa in this rational span has degree \(2h-4\) or \(2h\). The two degrees suffice for the present claim. The constant abscissas are \(0,H\).

## Reduction to a finite computation

Put \(B=(h^2-1)/2,\ s=BT,\ a=s^2-B^2,\ e=s^2-(B+1)^2,\ D_A=h^2 B^2,\ D_E=h^4\), so \(A=a/D_A,\ E=e/D_E\). The product of the first two numerator factors is \(\delta Y^2\), where \(\delta\) is monic, squarefree, of even degree, and supported on \((C-A)(C-E)\). For \(P=2Y\) and \(S=2aeX+D_Ea+D_Ae\) the norm is
\[
 S^2-ae\delta P^2=(D_Ea-D_Ae)^2 .
\]
The quadratic \(D_Ea-D_Ae\) has roots \(s^2=B^4/(B^2-h^2)\), and \(B^2-h^2=(B-1)^2-2\) is strictly between consecutive integer squares for \(B\ge4\). Thus the two roots form a single rational place. Every tested prime splits this root pair and is good for all coefficients, the degrees of the two collision factors, their squarefreeness, and their separation from the local roots.

The split local matrices, the valuation argument for integral reduction of rational solutions, the recovery of \(X\), and the square-root derivative constraints are those of ResonantH3AllPolynomialSections.md. In the general normalization, the prescribed values at the four zeros of \(ae\) are \(S=D_Ea+D_Ae\), and the final ordinary square test is \(\delta(1+CX)\). The verifier factors the collision polynomial by checking an explicit monic product over the indicated prime and verifies each claimed factor using the Frobenius criterion. A rational monic divisor reduces to one of these selections. Each selection determines at most one divisor over the local integers by Hensel uniqueness, because the monic reduction is squarefree. Each singular or unit branch is checked under both independent local embeddings.

There is a structural reason for full column rank. In the homogeneous system, write \(K=ae\delta\). The conditions at infinity give \(\deg(S^2-KP^2)\le4\). The conditions at the two collision roots make the polynomial divisible by the square of \(D_Ea-D_Ae\); the four zero conditions at the roots of \(ae\) make it divisible by \(ae\) as well. These polynomials are coprime and their product has degree eight. Thus \(S^2=KP^2\). Apart from the separately excluded \(\delta=ae\), \(K\) is nonsquare, so \(S=P=0\). The program also checks an actual full-rank minor by Gaussian elimination in every branch.

| \(h\) | Prime | Monic irreducible collision factor degrees |
|---|---:|---|
| 5 | 389 | 1,1,1,1,2,2,2,4,6 |
| 7 | 811 | 1,1,1,1,4,6,6,8 |
| 9 | 193 | 1,1,1,1,3,3,4,4,4,6,8 |
| 11 | 467 | 1,1,1,1,4,6,8,10,12 |
| 13 | 743 | 1,1,1,1,3,3,6,10,12,14 |
| 15 | 1093 | 1,1,1,1,1,1,3,3,7,7,10,10,14 |
| 17 | 1021 | 1,1,1,1,2,2,12,14,16,18 |
| 19 | 149 | 1,1,1,1,4,7,7,9,9,16,20 |

In each row the only surviving coefficient vectors of \(S\) agree in full with \(V,U,R\). The two adjacent sections have twist \(\delta=1\) and different degrees. The regular section occupies its own nontrivial twist. The known rational sections supply existence on each surviving branch; distinct factor selections or local signs cannot lift to it. The program records the exact per-verdict counts and a digest of the complete ordered list of tested branches and witnesses. Run verify-resonant-marked-polynomial-census.cjs and compare its output to resonant-marked-polynomial-census.json.

W122 supplied the marked Pell construction and the specialized subgroup method. W100 constructed the resonant family, derived the two-degree restriction, and performed the finite-branch descent and coefficient comparisons.
