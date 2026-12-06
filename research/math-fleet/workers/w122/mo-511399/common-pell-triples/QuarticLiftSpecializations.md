# Integral specializations of the sixteen restricted lifts

Continue [the full mixed-height calculation](QuarticMixedThroughSeven.md). Write \(M=1+X,\ N=1+BX,\ W=1+CX\) and keep its monic squarefree representatives \(S\). For the sixteen Chinese-remainder lifts \(W=SZ^2,\ \deg Z<8\), the known positive inputs \(B-1,X_+,X_-,R\) are the only ones that work at **any** integral parameter \(t\ge2\). This removes exceptional positive fibers as well as generic identities, across candidate degrees as high as eighteen. It makes no assertion about heights outside these sixteen polynomials.

For each such candidate \(X=(SZ^2-1)/C\) it suffices to test the reduced polynomial \(F=S(1+X)(1+BX)\). Whenever \(X\) is positive on these fibers, \(W>0\), so \(Z\ne0\) and this test is equivalent to the original one. The zero input and the four known ones give exact polynomial squares. The other eleven have even degree, square leading coefficient, and a nonzero remainder \(R_0=D_0^2F-P^2\) on clearing denominators of the polynomial part \(P/D_0\) of the square root at infinity. The [checker](verify-quartic-lift-specializations.mjs) finds the first positive threshold where Taylor coefficients certify \(R_0\ne0,\ 0<|R_0|<2|P|-1\) for all larger positive \(t\). No two distinct integer squares satisfy that inequality when one of them is \(P^2\).

| Square class index | Sign choice | Threshold for all larger positive \(t\) |
|---|---:|---:|
| 0 | 3 | 2 |
| 1 | 0 | 5 |
| 1 | 1 | 4808 |
| 1 | 2 | 4805 |
| 2 | 0 | 5094659 |
| 2 | 1 | 12151827 |
| 2 | 2 | 12151827 |
| 2 | 3 | 405142 |
| 3 | 1 | 3 |
| 3 | 2 | 13 |
| 3 | 3 | 3 |

The class order is \(1,BQ,BJG,JQG\). Each threshold includes the endpoint itself. An exhaustive residue sieve covers the 29,813,072 remaining candidate/parameter pairs from \(t=2\) to one below each threshold. None passes all the necessary quadratic-residue tests. The verifier reconstructs the polynomials and thresholds directly before making these tests.

## Degree eight when all odd zeros of the third factor are matched

There is no polynomial \(X\) of degree eight recurring infinitely often for which every odd root of \(W\) is matched with another factor. The four square classes above are exhaustive in this case. For \(S\ne1\) one has \(\deg Z<8\), already classified. For \(S=1\) there are four further one-parameter possibilities because \(\deg Z=8\). Write \(Z=Z_j+kC\), where \(Z_j\) is one of the four representatives with the selected sign at \(D\), and \(k\in\mathbb Q^\times\). Changing the overall sign allows this normalization. Then \(X=X_j+2kZ_j+k^2 C\).

If \(M\) were squarefree as a polynomial in \(t\), at least six of its eight odd roots would stay unmatched, since \(W\) is square and \(M,N\) have common roots only at \(t^2+1=0\). The same argument applies to the ten roots of \(N\). Thus both polynomials must have zero discriminant. Fraction-free Sylvester determinants give degrees 30 and 38 in \(k\) for the two resultants with their derivatives. Their gcds up to nonzero rational scalars are \(k^{16},k^{14},k^{14},k^{12}\) in order. The only possible parameter is zero, which gives degree less than eight. This proof does not classify the degree-eight branch where \(W\) carries unmatched odd roots.

~~~sh
node verify-quartic-lift-specializations.mjs
~~~
