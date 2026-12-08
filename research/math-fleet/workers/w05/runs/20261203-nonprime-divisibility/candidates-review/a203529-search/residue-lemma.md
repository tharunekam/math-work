# A sufficient condition at a single modulus

This mathematical note is separate from the numerical verification and awaits independent review. Let \(a_1,\ldots,a_n\) be distinct positive integers in \([1,L]\). Define \(P_q\) as the number of unordered distinct-index pairs whose sum is divisible by \(q\), and \(D_q=\sum_{j=0}^{n-1}\lfloor j/q\rfloor\).

Put \(k=\lfloor n/q\rfloor\). If every residue count is at most \(k+1\), then \(P_q\ge D_q\). In particular it suffices that \(\lceil L/q\rceil\le k+1\). This includes all \(q\ge\lceil L/2\rceil\), because \(q\ge n\) has \(D_q=0\).

Indeed partition the residues into orbits of negation. For a two-element orbit having counts \(A,B\le k+1\), the integer factors \(A-k,B-k\) lie in \([-k,1]\). Thus \((A-k)(B-k)\ge-k\), giving \(AB\ge k(A+B)-k(k+1)\). For a self-inverse bin of count \(A\), the identity
\[
 \binom A2-kA+\frac{k(k+1)}2=\frac{(A-k)(A-k-1)}2\ge0
\]
holds for every integer \(A\). Summing over the orbits counts each complementary pair once and gives \(P_q\ge kn-qk(k+1)/2=D_q\).

Without the count cap, the proof supplies an exact identity: each two-element orbit contributes a surplus \((A-k)(B-k)+k\), and each singleton contributes \((A-k)(A-k-1)/2\). This characterizes the obstacle when a complementary pair of classes has one count far above \(k\) and the other far below it.

A second elementary sufficient condition uses \(U=\lceil L/q\rceil\), \(h=U-k\), \(r=n-kq\), and \(g=\gcd(2,q)\). With \(x_i\) denoting the residue counts one has
\[
 2P_q=\sum_i x_i x_{-i}-\sum_{2i=0}x_i
 \ \ge\ 2Un-qU^2-gU.
\]
This follows by writing \(x_i=U-b_i\), where \(b_i\ge0\), and dropping the nonnegative sum \(\sum_i b_i b_{-i}\). Subtracting \(2D_q=qk(k-1)+2kr\) gives
\[
 2(P_q-D_q)\ge k(q-g)-gh+2hr-qh^2 .
\]
Neither bound establishes the universal first-nonprimes statement.
