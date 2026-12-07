# A stationary violation requires outgoing mass greater than 27t/16

Use the finite directed-square cover, part masses and normalized moments of FOURTH_MOMENT.md and BOUNDED_OUTGOING.md. Write \(x=Z_A,\ y=Z_B,\ Z=x+y,\ d=D_A,\ e=D_B,\ u=E_A=\sum_{i\in A}p_i(U_i-1)_+\), where here \(E_A\) denotes first overflow as in BOUNDED_OUTGOING.md. Let \(M_A,M_B\) be selected AAB and ABB face masses. At any stationary violating minimum of the unrestricted coefficient-eight inequality,
\[
 \max_v U_v>27t/16 .
\]
The same moment proof gives \(5t/3\) already using only the radial stationarity equality and the two part masses \(>t\), without differentiating separately on the two parts.

Scale \(t=1\) and choose \(1<A\le B\). Suppose \(U_v\le\kappa\) for every vertex, where \(\kappa\ge1\). From radial stationarity \(S=3(d+e)+8M=2Z<1\). Thus \(0\le Z\le1/2\). The margins satisfy
\[
 x^2/A\le d\le x,\qquad 0\le e\le y .
\]
Put \(s=x/Z\) when \(Z>0\); take any \(s\in[0,1]\) if \(Z=0\). Then \(x=Zs,\ y=Z(1-s)\). For the strengthened partwise bound, stationary scaling just the A coordinates gives \(3d-6(y-e)+8(2M_A+M_B)=0\). Using \(8M=2Z-3(d+e)\) gives
\[
 8M_A=4y-2x-3e,\qquad 8M_B=4x-2y-3d.
\]
Nonnegativity implies \(1/3\le s\le2/3\) when \(Z>0\).

Each row satisfies \(U_v\le\kappa(1-r_v)\), so \(AB\le\kappa(A+B-Z)\) and \(A\le2\kappa\). For \(A\ge\kappa\), this also gives
\[
 Z\le \kappa-(A-\kappa)^2/\kappa .
\]
A second capacity restriction uses \(T_B=\sum p_b(V_b-1)_+\le(\kappa-1)(B-y)\) and \(u=AB-A-B+Z-T_B\). Consequently
\[
 u\ge v_0=\max(0,A(A-\kappa-1)+Z+(\kappa-1)y)
 \quad\hbox{if } A\ge\kappa .
\]
Use \(v_0=0\) for smaller \(A\).

Let \(W=\sum p_b V_b(A-V_b)\) and \(Q\) be weighted alternating-square mass. The exact moment and pair Jensen bound of FOURTH_MOMENT.md give
\[
 W/A\ge 1-((A-1)y+x+e-u)/A,\quad
 8Q\ge4(W/A)^2-2A[d+(\kappa-1)u]+2(x-u)^2 .
\]
Here each second overflow is bounded by \((\kappa-1)\) times its first overflow. Every selected path completes with mass at most \(\kappa\), so \(Q\le\kappa M\). For any \(h\ge0\), use \(4(W/A)^2\ge8hW/A-4h^2\). This proves that the following expression is at most \(\kappa S-2\kappa Z=0\):
\[
 \begin{aligned}
 G_h={}&8h-4h^2-2\kappa Z-(8h/A)x-(8h/A)(A-1)y\\
 &+(3\kappa-2A)d+(3\kappa-8h/A)e + r u+2(x-u)^2,\qquad
 r=8h/A-2A(\kappa-1).
 \end{aligned}
\tag{1}
\]
Since \(2\kappa Z=\kappa S\), strict positivity of a lower bound in (1) rules out the configuration. The replay requires strictly positive price margins in every retained box. A capacity-infeasible box uses a strict upper-bound failure.

For any \(u\ge v_0\ge0\), completing the square gives
\[
 ru+2(x-u)^2\ge rx-r^2/8+2(v_0-x+r/4)_+^2 .
\]
When \(r\ge0\) it is also at least \(rv_0\). Bound the \(e\) term below by \(\min(3\kappa-8h/A,0)y\). Use the interval \([x^2/A,x]\) for \(d\). The rest of (1) is an explicit rational inequality in \(A,Z,s,h\).

The exact BigInt checker uses closed rational boxes covering \(1\le A\le2\kappa,\ 0\le Z\le1/2\). For each box it either proves capacity infeasibility or exhibits \(h\ge0\) for which the lower bound in (1) is strictly positive throughout. All operations enclose the result outwards on the grid \(1/49152\). The midpoint partition covers both endpoints. The 5/3 check treats \(s\in[0,1]\); the \(27/16\) check uses the two stationary side marginals to restrict \(s\in[1/3,2/3]\). Run node verify_stationary_cap.mjs and compare the resulting JSON with stationary-cap-result.json. The finite computation uses three scalar variables independently of the graph's support size. The direct arbitrary-weight theorem with cap \(t\) remains in BOUNDED_OUTGOING.md; these two stronger caps apply to stationary violations.
