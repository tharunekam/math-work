# Cubic coefficients of single distance bands can increase toward the middle

For every even order \(n=2m\ge6\), set \(D=J-I\) and let \(M\) and \(E\) be the 0–1 matrices of absolute distance \(m\) and \(m-1\), respectively. For three mark matrices write \(T(A,B,C)=[stu]\operatorname{per}(D+sA+tB+uC)\). Then
\[
T(E,M,M)<T(M,M,M).
\]
This rules out proving monotonicity of the full permanent by assuming that replacing any one distance in its raw cubic coefficient by a smaller distance can only increase that coefficient. It leaves the joint level-set inequalities and the original minimum question open.

## Counting the three distinguished edges

Expansion into permutations selects three ordered marked rows with distinct column images. If their set of row and column labels has union size \(v\), the remaining \(q=n-3\) rows admit exactly \(C_v=F(n-3,n-v)\) completions. Here \(F(q,r)\) counts bijections between sets of size \(q\) that avoid \(r\) disjoint prohibited pairs. Relabeling gives
\[
F(q,r)=\sum_{j=0}^r(-1)^j\binom rj(q-j)!.
\]
Let \(\tau\) exchange the endpoints of each edge of the matching \(M\). After choosing the first edge \((i,j)\), the other two chosen edges must be \((r,\tau r)\) and \((s,\tau s)\) with distinct row labels, avoiding row \(i\) and column \(j\).

When \(j=\tau i\), only row \(i\) is excluded. An ordered pair containing row \(j\) contributes \(2(n-2)\) choices with union size four. The \(n-2\) reverse pairs among other rows also have union size four. The other \((n-2)(n-4)\) pairs have union size six. Each marked matching edge contributes
\[
H_M=3(n-2)C_4+(n-2)(n-4)C_6.
\]
For \(j\ne \tau i\), rows \(i\) and \(\tau j\) are excluded, and the two special rows are \(\tau i\) and \(j\). Both special rows in either order, or opposite ordinary rows, give \(2+(n-4)=n-2\) choices of union size four. Exactly one special row gives \(4(n-4)\) choices of union size five. Ordinary rows from different pairs give \((n-4)(n-6)\) choices of union size six. Each marked edge of \(E\) contributes
\[
H_E=(n-2)C_4+4(n-4)C_5+(n-4)(n-6)C_6.
\]
There are \(n\) oriented edges in \(M\) and \(n+2\) oriented edges in \(E\). Subtracting gives
\[
nH_M-(n+2)H_E =6(n-2)C_4+2(n-4)\big[(n+6)(C_6-C_5)-(n-2)(C_5-C_4)\big].
\]
Freeing one prohibited pair shows \(F(q,r)-F(q,r+1)=F(q-1,r)\) in the indicated ranges. Thus \(C_6-C_5=F(n-4,n-6)\ge F(n-4,n-5)=C_5-C_4\ge0\). Since \(C_4>0\) (a derangement of \(q\ge3\) exists), the displayed difference is strictly positive.

## Independent arithmetic

The accompanying script uses exact subset dynamic programming for the polynomial permanent of \(D+xE+yM\). It compares \(6[y^3]\) and \(2[xy^2]\) to the formula at every even order from 6 through 16. It also evaluates the closed formula at all 254 even orders from 6 through 512. Run `node cubic-single-band-obstruction.js` to reproduce the receipt. This supporting result has no official original-root checker verdict.
