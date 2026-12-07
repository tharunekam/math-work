# Deleting an outgoing neighbourhood in a minimal mixed-cover violation

Normalize \(t=1\). Let \(S=3D+8M\). In a strict counterexample of least positive support, any proper induced weighted subgraph retaining total mass at least one has score at least one. We use only this minimality until the final two sections. The construction extends the unit-coordinate boundary reduction in REDUCTION.md.

## Multiple roots

Choose any nonempty subset \(X\) in side A whose common outgoing neighbourhood \(O\) in side B has mass \(s\ge1\). Write \(I=B\setminus O\), let \(R=\max_v U_v\), and delete \(X\cup I\). The retained graph has unchanged outgoing masses on \(O\) and total weight at least \(s\). Every root has zero residual. For a retained A vertex \(w\), write
\[
 A_w=\sum_{b\in O:b\to w}p_b,\qquad D_w=\sum_{z\in I:w\to z}p_z .
\]
Its new residual is \(h_w=(1-s+A_w)_+\), its old residual is \(r_w=(1-s+A_w-D_w)_+\), and \(h_w\le A_w/s,\ 0\le h_w-r_w\le D_w\). The first bound follows from \(0\le A_w\le s,\ s\ge1\). Thus the weighted growth of its residual square is at most \(2p_w A_wD_w/s\). Put \(\Psi=\sum_w p_w A_wD_w\) and \(D_I=\sum_{z\in I}p_zr_z^2\).

For every \(b\in O,\ w\notin X,\ z\in I\) with \(b\to w\to z\), and every \(v\in X\) with \(z\to v\), the four vertices form \(v\to b\to w\to z\to v\). If the opposite face \(\{b,w,z\}\) is selected, its mass is removed and can pay its wedge charge. Write \(M_0\) for the total mass of these selected opposite faces, counted once each. Otherwise all these squares require a selected face through their root. Every such face contains **exactly one** root. Let \(m_v^1\) denote the sum of the other two vertex products over selected faces containing \(v\) and no second member of \(X\), and \(C_v\) their completing-mass-weighted marginal, restricting to the rooted squares just defined. Each face completes with mass at most \(R\), so \(C_v\le Rm_v^1\).

Choose arbitrary nonnegative root multipliers \(\lambda_v\) such that \(\sum_{v\in X:z\to v}\lambda_v\ge1\) for every \(z\in I\). Counting only the unselected opposite faces gives
\[
 \Psi\le M_0+\sum_{v\in X}\lambda_v C_v,\qquad
 M-M'\ge M_0+\sum_{v\in X}p_vm_v^1 .
\]
The second bound uses two disjoint sets of removed faces. Consequently, writing \(S'\) for the retained score,
\[
 S'-S\le -3D_I+(6/s-8)M_0+
 \sum_{v\in X}\bigl((6/s)\lambda_v C_v-8p_vm_v^1\bigr).
\tag{1}
\]
If \(I\) is empty choose all multipliers zero. If every \(z\in I\) sends to total mass at least \(3R/(4s)\) in \(X\), choose \(\lambda_v=4s p_v/(3R)\). Either way the right side is nonpositive, contradicting \(S'\ge1>S\). Thus every such rooted set in a minimal violation has some \(z\notin O\) sending positive mass strictly smaller than \(3R/(4s)\) into \(X\). One may instead use individual upper bounds on the specific completing marginals in (1).

## A globally maximal outgoing row

If \(X=\{v\}\) and \(s=U_v=R\ge1\), take the single multiplier one. Every selected face through the root has marginal total \(m_v=m_v^1\). Equation (1) gives, with \(\Delta=1-S>0\),
\[
 \Delta+3D_I\le (6-8p_v)m_v .
\tag{2}
\]
In particular \(m_v>0,\ p_v<3/4\), without any restriction on the remaining vertices or sources. At a stationary counterexample \(8m_v=6I_v,\ I_v=\sum_{z\in I}p_zr_z\). Thus \(p_v\le 3/4-D_I/(2I_v)-\Delta/(6I_v)\).

## Keeping the actual residual

In the same deletion, \(h_w^2-r_w^2\le D_w(h_w+r_w)\). At stationarity \(r_w^2\le2Z_B\), and \(Z_B\le2Z/3<1/3\) by the two stationary side marginals. Put \(r_*=\sqrt{2Z_B}<9/11\). If \(r_w>0\), then \(A_w\ge s-1+r_w\). For \(s>1\) this gives \(r_w/A_w\le r_* /(s-1+r_*)\), also valid in product form at \(r_w=0\). Thus the factor \(2/s\) in the variance transfer improves to
\[
 \eta=1/s+r_* /(s-1+r_*).
\]
Use \(3\eta\Psi\) in (1). Since \(3\eta\le6/s\), opposite faces still pay for themselves. For the global maximum \(C_v\le s m_v\), so \(p_v<3s\eta/8\). By STATIONARY_OUTGOING_CAP.md, \(s>27/16\); the ratio \(s r/(s-1+r)\) decreases in \(s>1\) for \(0\le r\le1\) and increases in \(r\). Its upper endpoint at \(s=27/16,\ r=9/11\) is \(243/265\). Hence every globally maximum-outgoing vertex in a stationary minimal violation has
\[
 p_v<381/530<18/25.
\tag{3}
\]

## The root's selected source faces

Alternatively use \(h_w\le A_w/s\) only in the first term of \(D_w(h_w+r_w)\). The weighted sum of the other terms is
\[
 \sum_w p_w r_wD_w=\sum_{z\in I} p_z I_z,\qquad
 6I_z=3r_z^2+8m_z .
\]
The root contributes zero residual. Therefore
\[
 S'-S\le 3\Psi/s-\tfrac32 D_I+
    4\sum_{z\in I}p_zm_z-8(M-M') .
\]
A removed selected face with \(j\) vertices in \(I\) has a remaining budget of \(8-4j\) times its weight; \(j\le2\). The opposite selected face of a rooted square has \(j=1\) and pays its own \(3/s\) charge. A through-root path with \(v\) as source has \(j=0\), since its B vertex lies in \(O\). All other selected paths through \(v\) have \(j=1\). Each completing marginal in a rooted square is at most \(s\) times its unweighted marginal. With \(m_{v,\mathrm{src}}\) the marginal for source-\(v\) selected paths, this proves
\[
 \Delta+\tfrac32D_I\le(3-4p_v)m_v-4p_vm_{v,\mathrm{src}} .
\tag{4}
\]
A maximizing vertex whose only selected role is source consequently has \(p_v<3/8\). All weights and outgoing masses in (2)–(4) scale linearly with \(t>0\) after normalizing them by \(t\); \(\Delta,D_I\) use cubic scaling. The numerical conclusions constrain minimal stationary counterexamples and leave the unbounded mixed-cover problem open.

The native replay checks both the deletion inequality and the multiply rooted wedge-to-face accounting on 706 finite orientations, 13,137 mixed covers and 232,866 choices of root set and threshold. Among 93,739 qualifying deletions, 28,910 use more than one root. The dimension-independent statements follow from the displayed counting proof. Run node verify_maximum_row_deletion.mjs.
