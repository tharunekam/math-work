# Counting directions with an empty phase

Let \(x=g\) be a primitive element of \(E=\mathbb F_{q^2}\), \(y=x^q\), and \(M=q^2-1\). Put \(L_0=2(q-1)\). Write \(C_j\) for the coefficient of \(X^jY^{q-1-j}\) in \(V_{q-1}\) from projection-obstruction.md, using precisely the first \(L_0\) powers. These coefficients determine an integer lower bound on the longest empty run of the logarithms of the trace-one line.

Let \(W\subset E^\times\) be the norm-one subgroup, of order \(q+1\), and define
\[
f(w)=1+\sum_{j=0}^{q-1} C_j w^{-1-j},\qquad
P(z)=\prod_{i<L_0}(1-\operatorname{Tr}(z g^i)).
\]
For each \(s\in E^\times\) one has the exact field identity
\[
 f(s^{q-1}) = -\sum_{z\in s\mathbb F_q^\times}P(z).
\]
To prove it, sum \(H_s(T)=\prod_{i<L_0}(T-\operatorname{Tr}(s g^i))\) over \(T\in\mathbb F_q\). The constant monomial sums to zero and the positive multiples of \(q-1\) contribute \(-1\) times their coefficients. Here the two contributing exponents are \(q-1\) and \(2(q-1)\), whose coefficients are \(e_{q-1}\) and \(1\). The sign of the elementary symmetric term is positive in the field. At \(X=s,Y=s^q\) the monomial \(X^jY^{q-1-j}\) becomes \(w^{-1-j}\) for \(w=s^{q-1}\). On the other side, \(H_s(0)=0\) since the first \(q+1\) powers meet every base-field direction, assuming \(q\ge3\). For \(c\ne0\), \(H_s(c)=c^{L_0}P(s/c)=P(s/c)\). This gives the identity.

Let \(t=|\{w\in W:f(w)\ne0\}|\). Distinct nonzero values of \(f\) supply distinct cosets containing a phase \(z\) with \(P(z)\ne0\). Each such phase begins a length-\(L_0\) empty run. Also \(t\ge1\) since the constant coefficient of \(f\) is one and its other \(q\) exponents comprise all other residues modulo \(q+1\). The Fourier matrix of \(W\) is invertible in \(E\). Equivalently, the exact rank of the circulant matrix whose first row lists these \(q+1\) coefficients in cyclic exponent order equals \(t\), by Fourier diagonalization.

Write \(G\) for the longest empty run. All *maximal* empty-run lengths between successive marks are distinct, including zero lengths, because equal lengths would give two identical nonzero directed differences in the cyclic Sidon ruler. A maximal empty run of length \(L_0+i\) supplies \(i+1\) starting phases. Therefore
\[
    t\le\#\{z\ne0:P(z)\ne0\}
      \le \frac{(G-L_0+1)(G-L_0+2)}2,
\qquad
G\ge L_0-1+\left\lceil \frac{\sqrt{8t+1}-1}{2}\right\rceil.
\]
Lifting the complementary arc gives \(h(M-G)\ge q\). A uniform lower bound \(t\ge c q\) would yield an additional order-\(\sqrt q\) empty sites beyond \(L_0\). No uniform inequality of this strength is assumed or established.

The adjacent command \(\texttt{node verify-phase-support.cjs}\) computes every coefficient by the recurrence, evaluates \(f\) at all projective directions, and checks its exact value against independent sliding products over every phase. Across all 5,624 primitive generators of the 16 listed odd-prime quadratic fields, all direction identities and lower bounds passed. For example, at \(q=61\) the least support across 960 generators was 57. This certifies \(G\ge130\) for every such generator, while enumeration found the smallest actual \(G\) was 174. At \(q=5\), the minimum support is only one.
