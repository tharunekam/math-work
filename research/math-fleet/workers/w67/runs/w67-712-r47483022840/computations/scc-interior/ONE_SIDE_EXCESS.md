# Excess confined to one side forces the other side to have mass greater than two

Assume the support-minimal stationary reduction for the normalized square-cover inequality at coefficient eight. If every vertex with \(U_v>1\) lies on the same side, then the mass \(A\) of the opposite side exceeds two. The number and weights of the vertices with \(U_v>1\) are arbitrary. In particular, if exactly two strictly active vertices lie on one side, then at least one strictly inactive vertex lies on the opposite side. Otherwise the opposite part has mass less than two by active domination and all excess is confined to the two-active side.

Use the notation of FOURTH_MOMENT.md. Suppose \(1<A\le2\), all vertices of the first part have \(U\le1\), and the second part contains the entire strictly inactive set. Write \(z=Z_A\) and
\[
J=\sum_{v\in B}p_v e_v I_v,\qquad I_v=\sum_{i\to v}p_i r_i,\qquad
W=\sum_{v\in B}p_v e_v(A-U_v).
\]
The inequalities \(I_v\le A-U_v\) and \(e_v\le A-1\) imply
\[
J\le W,\qquad J\le (A-1)(z-D_A).
\]
For the second bound, interchange the sums in \(J\) and bound the outgoing excess-weight sum at each first-part vertex by \((A-1)U_i\). Here \(\sum_{i\in A}p_i r_i U_i=z-D_A\).

Let \(S_B=\sum_{v\in B}p_v U_v(A-U_v)\). The fourth-moment identity supplies
\[
S_B=A(1-Z)+(A-1)z+Z_B-D_B+W,\qquad
4(S_B/A)^2\le8Q+2A D_A-2z^2.
\]
The missing-path completion bound and stationarity yield \(8Q\le2Z-3(D_A+D_B)+6J\).

## Scaling the first moment

Set \(k=z/Z,\ x=D_A/Z,\ y=D_B/Z,\ s=J/Z\). We have \(0<Z<1/2\). The two stationary side-cost inequalities give
\[
1/3\le k\le2/3,\quad 0\le x\le2k-2/3,\quad
0\le y\le4/3-2k,\quad 0\le s\le(A-1)(k-x).
\]
Put \(c=1-[1+(A-2)k-y+s]/A\). The bracket is nonnegative because \(y\le4/3-2k\), \(Ak\ge1/3\), and \(s\ge0\). It is at most \(1+(2A-3)k\le A\), since \(s\le(A-1)k,\ A\le2,\ k\le1\). Hence \(0\le c\le1\).

Using \(W\ge J\) and the two square estimates gives the necessary inequality
\[
4(1-cZ)^2\le 2Z+(2A-3)Zx-3Zy-2k^2 Z^2+6Zs.
\]
After division by \(Z\), the difference between its left and right sides has the form \(4/Z+\mathrm{constant}+(4c^2+2k^2)Z\). On \(0<Z\le1/2\) it is minimized at \(Z=1/2\), since \(4c^2+2k^2<5\). This replacement preserves all coordinate ranges.

At the endpoint it is enough to disprove
\[
\left(1+k+\frac{1-2k-y+s}{A}\right)^2
\le 1+k-\frac13-\frac32y-\frac12 k^2+3s.
\tag{1}
\]
Indeed \((A-3/2)x\le x/2\le k-1/3\). For the remaining bound enlarge the \(s\)-range to \(0\le s\le(A-1)k\).

## A global polynomial with positive Bernstein coefficients

Use independent parameters \(a,b,c_0,d\in[0,1]\), writing
\[
A=1+a,\quad K=1+b,\quad Y=2(1-b)c_0,\quad S=aKd,\qquad
k=K/3,\quad y=Y/3,\quad s=S/3.
\]
These substitutions cover every remaining parameter, including the walls where an allowed interval collapses. Let \(V=A(3+K)+3-2K-Y+S\). Eighteen times \(A^2\) times the left side minus the right side of (1) is precisely
\[
P=2V^2+A^2(K^2-6K-12+9Y-18S).
\]
The multidegree of \(P\) is bounded by \((3,2,2,2)\). The tensor Bernstein coefficients on the full unit cube have common denominator 24. All 108 are positive. The minimum scaled coefficient is 288, so \(P\ge12\) everywhere.

Run \(\texttt{node verify_one_side.mjs}\). The discovery routine expanded the power polynomial and converted to Bernstein form. The independent verifier evaluates the original expression directly at the 108 tensor nodes and reconstructs its value there from the claimed Bernstein coefficients using reduced exact fractions. The tensor interpolation grids determine every polynomial with the displayed multidegree. Nonnegative Bernstein basis products sum to one on the cube. This proves the global lower bound and excludes (1) without any geometric subdivision.
