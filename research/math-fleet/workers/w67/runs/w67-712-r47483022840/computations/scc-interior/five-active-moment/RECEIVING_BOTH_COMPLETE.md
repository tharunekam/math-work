# The receiving-both five-active pattern is excluded at coefficient eight

Let a finite positively weighted bipartite tournament carry a family of missing triples meeting every alternating directed square. Write \(U_v\) for outgoing mass, \(r_v=(1-U_v)_+\) and \(M\) for total missing-triple mass. Set

\[
P=3\sum_vp_vr_v^2+8M.
\]

Assume a support-minimal stationary counterexample from REDUCTION.md, TWO_ACTIVE.md and EDGE_REVERSAL.md. Thus \(P=2Z<1\), where \(Z=\sum_vp_vr_v\), both full part masses exceed one, all vertex weights belong to \((0,1)\), and every vertex receives from a strictly active vertex. The square cover is inclusion-minimal.

**The strictly active vertices cannot have the receiving-both five-vertex pattern**

\[
a\to b\to c\to d\to a,\qquad a\to e,\qquad c\to e.
\]

The proof below uses nineteen exact integer box certificates. The same nineteen certificates cover all sixty complete active missing-face families and all relevant weight orders.

## Coordinates and existing necessary conditions

The five active weights are \(A,C,B,D,E\) in vertex order \(a,c,b,d,e\). Their residuals are \(\alpha,\gamma,\beta,\delta,\varepsilon\). Write \(p_i,r_i\) for the corresponding coordinates. All ten coordinates lie in the unit interval.

The full part masses \(a_{\rm tot},b_{\rm tot}\) satisfy

\[
a_{\rm tot}\le3-\beta-\delta-\varepsilon,\qquad
b_{\rm tot}\le2-\alpha-\gamma-E=1+q,\qquad q>0.
\]

The active outgoing masses are \((B+E,D+E,C,A,0)\). The incoming residual masses are

\[
I_i=(D\delta,B\beta,A\alpha,C\gamma,A\alpha+C\gamma).
\]

Write \(m_i\) for the part of missing marginal \(M_i\) supplied by specified active missing faces. Stationarity implies \(6I_i-3r_i^2-8m_i\ge0\). Missing pair marginals similarly admit lower bounds from any specified active missing faces.

The semantic rows of the certificates use the first moment, the active-edge and part-mass bounds, stationary marginal bounds, the individual deletion bound and the same-part merging bounds. Their formulas are given in FIVE_ACTIVE_QUADRATIC_EXCLUSIONS.md and SAME_PART_MERGING.md. The predecessor inequalities and their rational tangents are proved in FIVE_ACTIVE_PREDECESSORS.md and FIVE_ACTIVE_RATIONAL_TANGENTS.md.

For clarity, if \(j\) is the unique active predecessor of core vertex \(i\), let \(g=6r_j-8m_{ij}\). Let \(f_i\) be the specified active missing marginal at \(i\) from faces avoiding \(j\). Then

\[
p_jg\ge3r_i^2+8f_i.
\]

For any positive integers \(n,d\), the expression \(d^2g+3n^2p_j-6nd\,r_i\) is nonnegative. Multiplication by \(p_j\) bounds it below by \(3(dr_i-np_j)^2\). If \(h\) points to \(j\), then \(p_j\le1-r_h-(U_h^S-p_j)\), where \(U_h^S\) is the active outgoing mass of \(h\). Replacing the factor \(p_j\) in the displayed stationary inequality by this larger upper bound gives the sharp outgoing-cap row.

## Side-cost and deletion refinements

Let \(Z_A,Z_B\) be the contributions of the two sides to \(Z\), and put \(X_P=\sum_{i\in P}p_ir_i^2\). The two side-scaling stationary identities in SECOND_ORDER.md give

\[
4Z_P-2Z_{\rm other}-3X_P\ge0
\]

for either side \(P\), because the remaining expression equals eight times a nonnegative missing mass. For any assigned rational values \(k_i\),

\[
4Z_P-2Z_{\rm other}
-6\sum_{i\in P}k_i p_i r_i
+3\sum_{i\in P}k_i^2p_i\ge0.
\tag{1}
\]

This follows from \(r_i^2\ge2k_ir_i-k_i^2\). The certificates use multiples of one quarter for \(k_i\). The weaker side-cost rows use just \(2Z_P-Z_{\rm other}\ge0\).

Let \(\Delta=1-2Z>0\). The single-vertex deletion bound is

\[
\Delta\le3p_i^2(b_i-1+r_i),
\]

where \(b_i\) is the full opposite-part mass. For \(i=a,c\), the incoming mass is at most \(1-r_{\rm other}-E\le1\). For \(i=b,d,e\), it is at most two minus the other two residuals on its side. Consequently

\[
\Delta\le3p_i^2\quad(i=a,c),\qquad
\Delta\le6p_i^2\quad(i=b,d,e).
\tag{2}
\]

If \(U_i^{\rm in,max}\) denotes the incoming upper bound just described, \(p_i^2\le p_i\) gives \(\Delta\le3p_iU_i^{\rm in,max}\). At \(e\), the witness argument gives \(E\le1/2\), so the stronger row is

\[
2\Delta\le3E(2-\beta-\delta).
\tag{3}
\]

## Order-free mixed-square bound

The mixed squares through the first-part witness class \(W\) give

\[
8g\le6E\varepsilon,
\]

where \(g\) is the sum of \(\min(AD,AE,DE)\) when \(ade\) is ordinary and \(\min(CB,CE,BE)\) when \(cbe\) is ordinary. This is established in MIXED_SQUARES_RECONSTRUCTED.md. Since all weights are at most one, each minimum of three pair products is at least the product of all three weights. Division by \(E>0\) gives the order-free quadratic row

\[
6\varepsilon\ge8\bigl(\mathbf1_{ade\ {\rm ordinary}}AD+
\mathbf1_{cbe\ {\rm ordinary}}CB\bigr).
\tag{4}
\]

When an order is specified, the semantic verifier may instead apply the exact minimum. The two smallest weights attain both the minimum pair product and the minimum pair sum.

## Reciprocal active prices and three witness classes

Only the final three order charts use the following rows. Their complete active missing family is exactly \(\{abd\}\). The second maximum satisfies \(C\ge B,E\). The first selects the largest of \(A,D,E\).

Use active prices \(\lambda_i=1/p_i\). The scaled external active budget \(J_i=8p_i(M_i-M_i^S)\) then satisfies

\[
\sum_{i\in S}\lambda_iJ_i
=\sum_{i\in S}(6I_i-3r_i^2-8m_i)=:H.
\tag{5}
\]

Here the complete active face \(abd\) gives \(\sum_i m_i=AB+AD+BD\). The weighted cost of a missing face with active vertices \(i,j\) and inactive vertex of weight \(x\) is \(8x(p_i+p_j)\).

Let \(W\) consist of inactive first-part vertices receiving from neither \(b\) nor \(d\). Active domination forces \(e\to w\to b,d\). Let \(X\) consist of inactive second-part vertices \(a\to x\to c\), and \(Y\) of inactive vertices \(c\to y\to a\). Write \(w,x_I,y_I\) for the three masses.

Each \(W\) vertex makes directed squares with the active triples \(ade,cbe\). Each \(X\) vertex makes a square with \(acd\), and each \(Y\) vertex makes a square with \(acb\). All four active triples are ordinary in this complete family, so every square has a missing face through its inactive witness. The four classes of charged faces are disjoint. In particular, two different witness vertices give different faces because every charged face has exactly one inactive vertex.

Write \(g_1\) for the sum of the two smallest among \(A,D,E\). Since \(C\ge B,E\), the \(cbe\) pair sum is \(B+E\). The charges per unit witness mass therefore admit these nonnegative lower bounds,

\[
G_W=g_1+B+E,\qquad G_X=g_1,\qquad
G_Y=\begin{cases}
B+A & E\text{ is the first maximum},\\
B   & D\text{ is the first maximum},\\
B+E & A\text{ is the first maximum}.
\end{cases}
\tag{6}
\]

For \(X\), replacing \(E\) by \(C\ge E\) can only increase the sum of the two smallest weights. For \(Y\), that sum is \(B+\min(A,C)\), since \(C\ge B\). The three lower bounds on \(G_Y\) follow from the indicated orders. Thus the external budget obeys

\[
H\ge8(wG_W+x_IG_X+y_IG_Y).
\tag{7}
\]

Every subset of the three nonnegative charges also gives a valid right side.

Put \(s=2-\beta-\delta-\varepsilon\). Active domination and the first moment give

\[
w\ge\beta+\delta-1+\frac{1-Z}{q},\qquad
x_I\ge\gamma-B+\frac{1-Z}{s},\qquad
y_I\ge\alpha-D+\frac{1-Z}{s}.
\tag{8}
\]

Indeed \(a_{\rm tot}\le2-\beta-\delta+w\), \(b_{\rm tot}\le1+q\), and
\((a_{\rm tot}-1)(b_{\rm tot}-1)\ge1-Z\). Also \(a_{\rm tot}-1\le s\).
If \(v\) is the inactive common outgoing mass of \(a,c\), then
\(x_I=1-\alpha-B-E-v\), \(y_I=1-\gamma-D-E-v\), and \(v=1+q-b_{\rm tot}\).
These identities prove (8). Both \(q,s\) are positive.

Since \(Z<1/2\), for \(t>0\) and \(x>0\),

\[
\frac{1-Z}{x}\ge\frac1{2x}\ge\frac1t-\frac{x}{2t^2}.
\tag{9}
\]

The last difference is \((x-t)^2/(2xt^2)\). Choose rational \(t\) in the first bound of (8), and rational \(u\) in the two remaining bounds. This supplies affine lower bounds,

\[
\ell_W=\beta+\delta-1+1/t-q/(2t^2),\quad
\ell_X=\gamma-B+1/u-s/(2u^2),\quad
\ell_Y=\alpha-D+1/u-s/(2u^2).
\]

Because each lower pair cost in (6) is nonnegative, (7) gives, for every subset \(T\subseteq\{W,X,Y\}\),

\[
\boxed{
H-8\sum_{F\in T}\ell_FG_F\ge0.
}
\tag{10}
\]

The inequality also holds if an affine mass lower bound is negative. Equation (10) is quadratic in the ten coordinates. Its rational denominators are cleared before the certificate combination. The saved rows record the chosen subset and both rational tangency points.

## All 60 families and 540 order cells

The six possible active missing faces, in binary order, are \(acb,acd,abd,cbd,ade,cbe\). The core directed square requires at least one of the first four. This leaves sixty masks.

The first seven certificates require only the missing-face subsets \(3,5,6,12,20,24,49\). Every such certificate also applies to every superset. Together with the swap \(a\leftrightarrow c,\ b\leftrightarrow d\), they exclude fifty-two complete families independently of all weight orders.

The three complete-family certificates for masks \(1,17,18\) and their swaps exclude six further families. They retain dependence on which of \(ade,cbe\) are ordinary through (4), so their complete-family scope is recorded explicitly.

The last nine certificates treat every pair of weight orders for complete mask \(4=\{abd\}\). The swap gives all orders for mask \(8=\{cbd\}\). Every choice of a largest weight gives a valid weak order, including ties. Thus all sixty complete families are excluded.

The verifier loops over all sixty masks and all nine order pairs. The three kinds of argument cover 468, 54 and 18 order cells respectively, totalling 540.

## Exact arithmetic and audit

The nineteen certificates select 967 nonnegative integer multiples of quadratic semantic inequalities. The independent verifier evaluates each row formula at the origin, at the ten unit vectors and their doubles, and at the forty-five sums of two different unit vectors. Interpolation exactly recovers its constant and all 65 monomial coefficients.

All 63,822 reconstructed coefficients matched the separately constructed symbolic discovery arrays. The verifier then uses BigInt for every row combination and unit-box comparison. If its combined inequality is \(c\cdot z\le B\), the coordinate bound \(z\in[0,1]^{65}\) gives \(c\cdot z\ge\sum_j\min(0,c_j)\). Every certificate satisfies

\[
\sum_j\min(0,c_j)-B>0.
\]

The smallest strict integer gap is 10,627,767. The discovery LP is absent from the verifier. One preliminary floating-point infeasibility report failed the exact box comparison. It was discarded. The final three certificates use strictly verified integer multipliers obtained after normalizing the discovery rows.

The standalone replay reads the adjacent JSON data,

\[
\texttt{node verify\_receiving\_both\_complete.mjs}.
\]

The initial semantic replay used the isolated JavaScript runtime during the native workspace outage. Its receipt records the exact data, source and output. Kernel formalization of the chart arithmetic remains pending.

This excludes one of the two five-active patterns. The duplicated-neighbourhood pattern, larger active supports and the registered Erdős 712 theorem remain open.
