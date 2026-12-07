# Sharp coefficient for square covers of one path type

For a finite weighted bipartite tournament write \(U_v\) for outgoing mass, \(L=A+B\) for total mass and \(D_t=\sum_v p_v(t-U_v)_+^2\). If an all-ABB or all-AAB subfamily of the selected missing faces hits every alternating directed square, the exact universal coefficient is
\[
 \boxed{K_*=9-3\sqrt5.}
\]
For every \(t\ge0\) and \(K\ge K_*\),
\[
 t^3-(t-L)_+^3\le 3D_t+KM.
\]
For each \(0\le K<K_*\) some finite weighted orientation and all-ABB missing cover violates this inequality at threshold one. Already for \(K=2\), the explicit 15-by-15 rational example in the accompanying verifier has \(3D_1+2M=8089/8100<1\).

## Finite order and inversion cost

The case \(t=0\) is immediate; otherwise scale all masses by \(1/t\). Reverse the parts if necessary to work with an ABB cover. Order vertices \(b_i\) by nondecreasing \(U_{b_i}\) and give them consecutive intervals of lengths \(p_i\) on \([0,B]\). Write \(V(u)=U_{b_i}\) throughout its interval. For a fixed \(a\in A\), flag \(u\) if \(b_i\to a\), and call an ordered pair \(u<v\) an inversion of this row when \(u\) is flagged and \(v\) unflagged. Let \(J_a\) be the area of these pairs.

For \(i<j\) the mass of \(b_i\to a\to b_j\) is at most that of \(b_j\to a\to b_i\): their difference is \(U_{b_i}-U_{b_j}\). To hit all squares using \(i,j\) with ABB faces, the full middle set of one of those two paths is needed. The inexpensive choice consists of the inversions. Thus
\[
 C_B=\sum_a p_aJ_a=\sum_{i<j}p_i p_j\min(x_{ij},x_{ji})\le M .
\]
This minimum is attained by selecting all smaller middle classes. All displayed integrals below are finite sums of integrals of constant or polynomial functions on intervals; fractional pieces of a vertex are used only to evaluate these sums.

## Prefix inequality

Let \(S=\min(B,1)\). In the first \(S\) units of B-interval mass let \(s_a\) be the flagged mass in row \(a\), and \(J_a^{\rm in}\) its inversion area. Then
\[
 s_a^2+2J_a^{\rm in}=2\int_{\substack{0\le u\le S\\u\text{ flagged}}}(S-u)\,du .
\tag{1}
\]
Indeed the right side counts, with factor two, choices of a later position after each flagged position. Later flagged positions contribute \(s_a^2\) in total and later unflagged positions contribute \(2J_a^{\rm in}\).

For \(0\le K\le6\), the following holds in each row:
\[
3(1-U_a)_+^2+KJ_a\ge
 3(1-S)^2+
 K\int_{\substack{0\le u\le S\\u\text{ flagged}}}(1-u)\,du .
\tag{2}
\]
If \(B\le1\), then \(S=B\), the residual is \(1-B+s_a\), and (1) proves (2) after discarding \((6-K)(1-B)s_a+(3-K/2)s_a^2\). If \(B\ge1\), let \(c\) be the unflagged mass outside the first unit. Then the residual is \((s_a-c)_+\) and \(J_a\ge J_a^{\rm in}+s_a c\). Using \((s_a-c)_+^2+2s_a c\ge s_a^2\) and \(K/2\le3\) proves (2).

Weight (2) by \(p_a\) and sum it. At each prefix position the mass of flagged \(A\)-rows is exactly \(V(u)\). Retain the \(B\)-variance terms only on the prefix:
\[
3D_1+K C_B\ge 3A(1-S)^2+
 \int_0^S [3(1-V(u))_+^2+K(1-u)V(u)]\,du .
\tag{3}
\]

For \(0\le z\le6,\ V\ge0\) one has \(3(1-V)_+^2+zV\ge z-z^2/12\). On \(V\le1\) the difference is \(3(V-1+z/6)^2\), and on \(V\ge1\) it is \(z(V-1)+z^2/12\). Apply this with \(z=K(1-u)\). If \(B\ge1\), then the right side of (3) is at least
\[
 \int_0^1[K(1-u)-K^2(1-u)^2/12]\,du=K/2-K^2/36.
\tag{4}
\]
For \(B<1\le A\), the loss from truncating the integral at \(B\) is at most \(K(1-B)^2/2\). The term \(3A(1-B)^2\) covers it, so (4) also holds. At \(K=K_*\), (4) equals one. Its monotonicity on \([0,6]\) and nonnegativity of \(M\) suffice for all larger coefficients.

It remains to consider \(A,B\le1\) and \(L\ge1\), or \(L\le1\). Weighted Cauchy always gives \(D_1\ge(L-AB)^2/L\) in these cases since all rows have \(U_v\le1\). Hence \(3D_1\ge3L(1-L/4)^2\) for \(0<L\le2\). For \(L\le1\) its excess over \(1-(1-L)^3\) equals \(L^2(24-13L)/16\ge0\). For \(1\le L\le2\), it is at least \(3/2\): in fact \(16[L(1-L/4)^2-1/2]=(L-2)(L^2-6L+4)\ge0\). Zero total mass is immediate.

## Sharp family

For \(0\le K<K_*\) give each of \(N\) vertices \(b_i\) weight \(1/N\). Give \(a_i\) weight \(V_i=1-c_i/6\), where \(c_i=[K(N-i)+3]/N\). Direct \(b_i\to a_i\), with \(a_j\to b_i\) for \(j\ne i\). The \(A\)-residuals are \(1/N\) and the \(B\)-outgoing masses \(V_i\) increase with \(i\). The minimum ABB cover consists of all \(b_i\to a_i\to b_j\) for \(i<j\). Its cost is \(N^{-2}\sum_i(N-i)V_i\). Therefore
\[
\begin{aligned}
3D_1+KM
 &=N^{-1}\sum_{i=1}^N[3(1-V_i)^2+c_iV_i]
 =N^{-1}\sum_{i=1}^N[c_i-c_i^2/12]\\
 &=K/2-K^2/36
   +(3-3K/4+K^2/24)/N
   +(-3/4+K/4-K^2/72)/N^2 .
\end{aligned}
\]
The finite values tend to \(K/2-K^2/36<1\), and \(L>1\). For \(K=2,\ N=15\), these weights are \(p_{a_i}=(57+2i)/90,\ p_{b_i}=1/15\); the exact objective is \(8089/8100\). This lower example concerns the scalar square-cover coefficient and makes no claim against the registered Erdős statement.

For \(0\le K\le6\) the same family shows that the infimum of \((3D_t+K C_B)/t^3\) under \(B\ge t>0\) is exactly \(K/2-K^2/36\). For \(K\ge6\) the infimum is two: (4) at six supplies the lower bound; transitive threshold orientations with both part masses one and uniformly spaced alternating vertices have \(C_B=0\) and \(3D_1\to2\).
