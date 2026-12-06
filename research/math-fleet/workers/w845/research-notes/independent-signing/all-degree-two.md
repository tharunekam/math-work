# A signed nine-factor partition product of height two

Take positive-multiplicity rows of weights 2 through 9 to be geometric. In increasing weight order their ratios are \(+,+,-,+,-,+,-,-\). The row of weight 1 repeats a block of 10,080 signs. The certificate supplies the entire block, including its constant sign \(+1\).

Write \(A(X)\) for that signed block polynomial and
\[
 D(X)=\prod_{w=2}^9(1-s_w X^w).
\]
The supplied polynomial \(P(X)\) has degree 10,035 and coefficients in \(\{-2,-1,0,1,2\}\). Integer polynomial multiplication verifies \(D(X)P(X)=A(X)\) at every coefficient. This is an exact identity of polynomials of degree 10,079. Accordingly the unshifted infinite nine-row product is
\[
 \frac{A(X)}{1-X^{10080}}\prod_{w=2}^9\frac1{1-s_wX^w}
 =\frac{P(X)}{1-X^{10080}}.
\]
Each period consists of the coefficients of \(P\) and 44 trailing zeroes. In one period the exact counts for \(-2,-1,0,1,2\) are 496, 2,656, 4,408, 2,204 and 316. The first coefficient of absolute value two occurs at unshifted degree 8. The initial factor in the original question shifts the exponents by nine. The existence of a signing of height one remains open.

Run `node all-degree-two.js all-degree-two-witness.json` to check the raw row, both finite polynomials and the infinite identity. A second BigInt computation starts directly from two copies of row 1 and applies the eight geometric coefficient recurrences, verifying every output through degree 20,159. In the product-numerator string the five symbols `a b 0 c d` encode \(-2,-1,0,1,2\). The current certificate makes no minimal-period assertion.
