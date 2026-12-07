# Coefficient eight for arbitrary weights with all outgoing masses at most 25t/18

For any finite weighted bipartite tournament and any mixed directed-path cover of its alternating squares, put \(D_t=\sum p_v(t-U_v)_+^2\), let \(M\) be selected face mass and \(L\) total mass. If every \(U_v\le(25/18)t\), then
\[
 3D_t+8M\ \ge\ t^3-(t-L)_+^3 .
\tag{1}
\]
There is no stationarity assumption and no bound on support sizes or source counts. The simpler cap \(4t/3\) has a shorter exact replay. The scalar inequalities below reduce (1) to a compact parameter check.

## Domain of a strict counterexample

Scale \(t>0\) to one. Let \(A\le B\) be the part masses, \(\kappa=25/18\) or \(4/3\). Use \(x=Z_A,y=Z_B,d=D_A,e=D_B,z=x+y,\ u=\sum_{i\in A}p_i(U_i-1)_+\). The small-\(L\) and both-parts-at-most-one cases follow from SHARP_ONE_TYPE_BLOCK.md; when \(A,B\le1\) all outgoing masses are automatically at most one. A remaining violation has \(B\ge1,\ S=3(d+e)+8M<1,\ d+e<1/3\). The edge identity gives \(AB\le\kappa(A+B)\), hence \(A\le2\kappa\), and \(x^2\le Ad<2\kappa/3<1\).

If \(A<1\le B\), then \(z\ge A+B-AB\ge1\), so \(L>3\) by \(z^2\le L(d+e)\). The inequality \(z\ge(1-A)L+A^2\) also gives \(d+e\ge4A^2(1-A)\). For \(A\le1/2\), \(d+e\ge L/4>1/3\). For \(1/2\le A\le8/9\), \(4A^2(1-A)\ge256/729>1/3\), as shown in BOUNDED_OUTGOING.md. Thus this case only needs \(8/9\le A\le1,\ 0\le x\le1\). The forthcoming term \(-8h(A-1)y/A\) is nonnegative and is dropped on this interval. Its \(e\) and \(u\) bounds below do not use \(y\). The corresponding dummy \(y\) coordinate in the code is zero.

For \(A\ge1\), let \(w\) be the total mass of strict active B vertices (those with \(V_b<1\)). Then \(y^2\le e w\) by weighted Cauchy. The incoming mass identity and \(u\le(\kappa-1)A\) show
\[
 (A-1)w+y\ \le \sum_b p_b(A-V_b)=A-x+u\le\kappa A-x .
\]
Thus
\[
 y\le\kappa A-x,\qquad (A-1)y^2\le e(\kappa A-x-y).
\tag{2}
\]
For \(A\ge\kappa\), the capacity inequalities in STATIONARY_OUTGOING_CAP.md use only the outgoing cap and edge identity, so they also apply here:
\[
 z\le\kappa-(A-\kappa)^2/\kappa,\qquad
 u\ge v_0=\max(0,A(A-\kappa-1)+z+(\kappa-1)y).
\]
Elsewhere take \(v_0=0\). Moreover \(AB\le\kappa(A+B-z)\) implies \((A-\kappa)B\le\kappa(A-z)\). Combine it with \(y^2\le B e\) to obtain a second independent lower bound,
\[
 (A-\kappa)y^2\le e\,\kappa(A-z).
\tag{3}
\]
The checker divides (2) or (3) only with a positive upper denominator, treats impossible positive-numerator cases separately, and conservatively discards unnecessary bounds on shared interval endpoints.

## Lower bound and exact verification

The pair moment from FOURTH_MOMENT.md and BOUNDED_OUTGOING.md, the cap \(Q\le\kappa M\) on alternating-square mass and the tangent \(4w^2\ge8hw-4h^2\) give, for any \(h\ge0\),
\[
 \begin{aligned}
 \kappa(S-1)\ge{}&8h-4h^2-\kappa-(8h/A)x-(8h/A)(A-1)y\\
 &+(3\kappa-2A)d+(3\kappa-8h/A)e+ru+2(x-u)^2,\qquad
 r=8h/A-2A(\kappa-1).
 \end{aligned}
\tag{4}
\]
Bound \(d\) between \(x^2/A\) and \(\min(x,1/3-e)\), and \(e\) between the lower bounds (2),(3) and \(\min(y,1/3-d)\) when \(A\ge1\); for smaller \(A\) simply use \(0\le e\le1/3-d\). Eliminate \(u\) by
\[
 ru+2(x-u)^2\ge rx-r^2/8+2(v_0-x+r/4)_+^2,
\]
and, if \(r\ge0\), also \(ru+2(x-u)^2\ge r v_0\). Now (4) needs only the three bounded real coordinates \(A,x,y\).

The BigInt replay outwardly encloses these quantities on a grid of mesh \(1/49152\). Each certified rational box either violates a displayed necessary condition or has a specific nonnegative tangent price giving \(\kappa(S-1)\ge0\). The unions cover the full domain. At \(\kappa=4/3\) the proof visits 2,402 boxes; at \(\kappa=25/18\) it visits 10,248. Run node verify_direct_outgoing_cap.mjs and compare with direct-outgoing-cap-result.json. The general graph step and all hypotheses occur explicitly above. The native comparator and the source-only scalar Lean helper are tracked separately.
