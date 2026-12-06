# Independent binary digits force coefficient 2 in degree 22

For each row \(1\le k\le9\), choose an arbitrary infinite sequence \(s_{k,j}\in\{-1,1\}\). Consider the unshifted product
\[
 P(X)=\prod_{k=1}^9\prod_{j\ge0}(1+s_{k,j}X^{k2^j}).
\]
Binary expansion makes the coefficient of \(X^{km}\) in row \(k\) exactly the product of the selected binary signs of \(m\). This permits arbitrary variation in both indices.

**Proposition.** If the coefficients of \(P\) through degree 21 lie in \(\{-1,0,1\}\), then \([X^{22}]P=2\). The obstruction occurs in degree 31 of the original shifted product. The cutoff is sharp for this family.

For each positive degree \(d\), put \(m_d=\#\{(k,j):1\le k\le9,\ k2^j=d\}\). Replacing \(X\) by \(-X\) normalizes \(s_{1,0}=1\) and preserves flatness and the coefficient in the even degree 22. Having multiplied the factors of degree below \(d\), write \(C\) for the polynomial modulo \(X^{23}\). If \(u\) of the \(m_d\) new signs are negative, the degree-\(d\) coefficient becomes \([X^d]C+m_d-2u\). All earlier coefficients are unchanged. When this integer lies between \(-1\) and 1, multiply \(C\) by \((1+X^d)^{m_d-u}(1-X^d)^u\) and retain the resulting history. Start at \(C=1\), and try every \(u\) from 0 to \(m_d\) subject to the normalization in degree 1. This visits every possible normalized product through degree 22 because factors of higher degrees have constant term one and do not change this truncation.

The numbers of surviving grouped histories in degrees 1 through 22 are
\[
 1,1,2,4,6,12,16,16,13,20,8,14,7,8,7,14,4,3,2,2,1,0.
\]
The single degree-21 history has the following negative counts in increasing order of the nonempty degrees.

| \(d\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 | 16 | 18 | 20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| \(m_d\) | 1 | 2 | 1 | 3 | 1 | 2 | 1 | 4 | 1 | 1 | 2 | 1 | 4 | 1 | 1 |
| \(u\) | 0 | 1 | 1 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |

Its degree-22 coefficient is 2. The degree 22 has odd part 11, so \(m_{22}=0\). This proves the claim.

The accompanying exact JavaScript certificate includes a second enumeration that keeps both orientations and labels every sign by its original row and bit. It forms each signed multiplicity by binary expansion and computes the nine-row convolution with integer arithmetic. Its final 48 labelled assignments satisfying flatness through 21 all have coefficient 2 at 22. The JSON receipt contains the complete per-degree counts from both enumerations. This is an obstruction for independently multiplicative binary digits. The original MO151173 problem allows arbitrary signs at each multiplicity.
