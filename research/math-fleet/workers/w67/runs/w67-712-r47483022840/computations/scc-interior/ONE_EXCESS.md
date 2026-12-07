# A lone strictly inactive vertex requires opposite mass greater than three

Consider an arbitrary support-minimal stationary counterexample to the normalized bipartite square-cover inequality with coefficient eight. Suppose it has exactly one vertex \(v\) with outgoing mass greater than one. **The full mass of the part opposite \(v\) is greater than three.**

Every vertex is dominated by a strictly active vertex. Consequently the side containing a lone strictly inactive vertex must have at least four strictly active vertices: their outgoing masses are all less than one and their out-neighbourhoods cover the opposite side. In particular, every six-active orientation with a three-by-three active split requires at least two strictly inactive vertices. Vertices with outgoing mass exactly one are allowed in any number.

## The one-overflow row bound

Write \(A>1\) for the opposite mass and suppose \(A\le3\). The exceptional vertex has weight \(0<w<1\), outgoing mass \(1+e\), and incoming mass \(s=A-1-e\). Write \(s=(A-1)u\), so \(0\le u\le1\) and \(e=(A-1)(1-u)\). Use \(Z,Z_A,Z_B,D_A,D_B,Q,M\) from FOURTH_MOMENT.md. Put \(z=Z_A\) and \(D=D_A+D_B\). The stationary reduction gives \(0<Z<1/2\) and \(8M=2Z-3D\).

Let \(I=\sum_{a\to v}p_a r_a\). Then \(I\le z\) and \(I\le(1-w)s\), since every predecessor of \(v\) has outgoing mass at least \(w\). Stationarity gives \(8M_v=6I\), where \(M_v\) is the missing marginal at \(v\). The missing faces through \(v\) have total mass \(wM_v\le M\). Hence
\[
6wI\le 2Z-3D\le2Z-3D_A.
\]
The completion capacity estimate is \(8Q\le2Z-3D+6weI\), since only triples ending at \(v\) can have completion mass exceeding one.

There is no outdegree excess in the part of mass \(A\). The fourth-moment identity therefore gives
\[
4(S_B/A)^2\le 8Q+2A D_A-2z^2,\qquad
S_B=A(1-Z)+(A-1)z+Z_B-D_B+wes.
\]
Here \(S_B=\sum_{b\in B}p_b U_b(A-U_b)\). The stationary side-cost inequalities are
\[
3D_A\le4Z_A-2Z_B,\qquad 3D_B\le4Z_B-2Z_A.
\]
Write \(k=z/Z,\ x=D_A/Z\). The two side inequalities imply \(1/3\le k\le2/3\), \(0\le x\le2k-2/3\), and \(Z_B-D_B\ge z-Z/3\). With
\[
Y=wes/A,\qquad c=1-k+1/(3A)
\]
we have \(S_B/A\ge1-cZ+Y>0\). Combining the bounds and dropping the nonpositive term \(-3D_B\) yields the necessary inequality
\[
4(1-cZ+Y)^2
\le 2Z+(2A-3)Zx-2(kZ)^2+
 e\min\{6wkZ,\ 6w(1-w)s,\ Z(2-3x)\}.
\tag{1}
\]

## Reduction to the endpoint \(Z=1/2\)

For fixed \(A,k,u,w,x\), (1) is equivalent to three inequalities, one for each argument of the minimum. Subtract the corresponding right hand side and divide by \(Z>0\). The expression for each branch is
\[
G(Z)=C/Z+\text{constant}+(4c^2+2k^2)Z.
\]
The coefficient \(C\) equals \(4(1+Y)^2\) in the first and third branches. In the middle branch it equals \(4(1+Y)^2-6(1-w)A Y\). Since \(1\le A\le3\), the inequalities
\[
Y\le w(A-1)^2/(4A)\le w/3,\qquad
4(1+Y)^2-6(1-w)A Y\ge4-(10-18w)Y\ge3
\]
hold. For the last estimate, if \(10-18w\) is positive, use \(10w-18w^2\le25/18\); otherwise the lower bound is already four. Also \(0<c\le1\) and \(4c^2+2k^2<5\). Therefore
\[
G(Z)-G(1/2)=(1/2-Z)\bigl(2C/Z-4c^2-2k^2\bigr)\ge0.
\]
If all three required inequalities hold at the original \(Z\), all hold at \(Z=1/2\) with the same remaining coordinates.

## Four-dimensional exact contradiction

At this endpoint set
\[
L_0=(1+k)/2-1/(6A)+w(A-1)^2u(1-u)/A,\quad
K=\min\{1,3wk,6w(1-w)(A-1)u\}.
\]
A necessary condition is existence of \(x\in[0,2k-2/3]\) such that
\[
4L_0^2\le 1-k^2/2+
 \max(0,A-3/2)x+e\min(K,1-3x/2).
\tag{2}
\]
Replacing the coefficient of \(x\) by its nonnegative part only weakens (1).

The domain is \(1\le A\le3,\ 1/3\le k\le2/3,\ 0\le w,u\le1\). The certificate partitions this rectangular domain into 1,949 closed boxes by rational midpoint splits. In a given box let lower and upper coordinate endpoints have superscripts \(-,+\). A lower bound for \(L_0\) uses \(k^-,A^-,w^-\) and the smaller endpoint value of \(u(1-u)\). This uses monotonicity of \((A-1)^2/A\) for \(A\ge1\) and nonnegativity of every factor in that term. The resulting lower bound is positive.

For the right side of (2), use \(k^-\) in the negative square, \(A^+\) in the coefficient of \(x\), \(e^+=(A^+-1)(1-u^-)\), and \(0\le x\le2k^+-2/3\). The upper bound on \(K\) uses \(w^+,k^+,A^+,u^+\) together with the maximum of \(w(1-w)\) on its interval. The latter is \(1/4\) when \(1/2\) lies in the interval, and otherwise equals the larger endpoint value.

The resulting function of \(x\) is concave and piecewise linear. Its exact maximum is attained at one of the two endpoints or at the breakpoint \(2(1-K^+)/3\) clipped to the interval for \(x\). The independent verifier evaluates those three rational numbers and compares the resulting upper bound to \(4(L_0^-)^2\). All 1,949 comparisons are strict, contradicting (2). The smallest certified rational gap is
\[
1468670929/20448339296256.
\]

Run \(\texttt{node verify_one_excess.mjs}\) beside the preorder subdivision. The generator used integer arithmetic rounded outwards on a grid of denominator \(50,331,648\). The independent verifier uses reduced BigInt fractions throughout and computes the endpoint-and-breakpoint envelope directly. The exact subdivision has 3,897 nodes and depth 23. This is a dimension-independent mathematical exclusion under the stationary reduction, backed by an exact rational subdivision. Its Lean kernel formalization remains pending.
