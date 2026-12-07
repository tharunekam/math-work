# Deleting arbitrary roots with independently priced opposite vertices

Scale \(t=1\) and use the notation of MAXIMUM_ROW_DELETION.md; put \(R=\max U\), \(\Delta=1-(3D+8M)>0\). In a support-minimal counterexample choose **any nonempty** root set \(X\subset A\) and **any** anchors \(O\subset B\) of mass \(s\ge1\). No uniform arc orientation between \(X\) and \(O\) is required. Write \(P_b=\sum_{v\in X:b\to v}p_v\), \(r_b=(1-U_b)_+\), \(D_X=\sum_{v\in X}p_vr_v^2\), and
\[
 K_b=3p_b\big[(1-U_b+P_b)_+^2-r_b^2\big],\qquad \theta={3R\over4s}.
\]
A positive-support violating model has \(R>0\). For \(b\in O,z\notin O\) put
\[
 C_{bz}=\sum_{v\in X:z\to v\to b}p_v,\qquad
 F_{bz}=\min(1,C_{bz}/\theta),\qquad
 W_{bz}=\sum_{w\in A\setminus X:b\to w\to z}p_w .
\]
Define the cost of unrepaired wedges ending at \(z\) by
\[
 T_z={6p_z\over s}\sum_{b\in O}p_b W_{bz}(1-F_{bz}).
\]
Then without stationarity or restrictions on the number of selected sources,
\[
 \boxed{\quad
 \Delta\le -3D_X+\sum_{b\in O}K_b+
   \sum_{z\notin O}\min\bigl(K_z,\ T_z-3p_zr_z^2\bigr).\quad}
\tag{1}
\]
Every expression on the right depends only on the weighted orientation and \(X,O\). The selected faces enter the left-hand score only.

## Accounting for a prescribed deleted set

Delete \(X\) and an arbitrary \(Y\subseteq B\setminus O\). Each retained B vertex has exact variance increase \(K_b\); each deleted vertex removes its old deficit term. At a retained A vertex \(w\), the newly deleted outgoing B mass is \(\sum_{z\in Y:w\to z}p_z\). Its residual after deletion is at most \((1-s+A_w)_+\le A_w/s\), where \(A_w=\sum_{b\in O:b\to w}p_b\). Additional retained B vertices can only lower this residual. The difference of squared residuals is at most \(2A_w/s\) times the newly deleted outgoing mass. Thus the A-row increase is at most \(6/s\) times the mass of all \(b\to w\to z\) wedges with \(b\in O,w\notin X,z\in Y\).

A selected opposite wedge face is deleted and pays for itself, since its budget is eight and \(6/s\le6\). For any other wedge, each \(v\in X\) counted by \(C_{bz}\) generates the square \(v\to b\to w\to z\to v\), hence at least one selected through-root face. Give such a root weight \(p_v/\theta\). The total witness weight is at least \(F_{bz}\), leaving an unpaid fraction at most \(1-F_{bz}\). All selected through-root faces in these squares contain just one root. Their completing mass is at most \(R\), so their weighted repair cost is at most \(6R/(s\theta)=8\) times their removed face mass. The sets of through-root and opposite faces are disjoint. Summing the remaining fraction over old wedges leaves at most \(\sum_{z\in Y}T_z\).

The retained total mass is at least \(s\), and it has strictly fewer positive vertices. Its score is therefore at least one. Each \(z\) had arbitrary status: keeping it costs \(K_z\); deleting it costs at most \(T_z-3p_zr_z^2\). Choosing the cheaper option independently gives (1).

## Degree-only cut and the neighbourhood version

The inequalities
\[
 C_{bz}\ge(P_z-P_b)_+,\qquad
 W_{bz}\le\min(U_b-P_b,\ A-p(X)-U_z+P_z)
\]
follow by restricting the rows to \(X\) and \(A\setminus X\). They give an upper bound on \(T_z\) involving only the original and post-root B outgoing masses and the anchor weights. Replacing \(T_z\) by this upper bound preserves (1).

If \(O\) is the exact common outgoing neighbourhood of \(X\), every \(P_b=0\) on \(O\). For \(P_z\ge\theta\) all wedges are fully repaired and the deletion costs at most \(-3p_zr_z^2\). For \(0<P_z<\theta\) the vertex can instead be kept. Consequently
\[
 \Delta+3D_X+3\sum_{z:P_z\ge\theta}p_z r_z^2
 \le\sum_{0<P_z<\theta}3p_z\big[(1-U_z+P_z)_+^2-r_z^2\big].
\]
In particular some \(z\) of positive weight has \(0<P_z<\theta\) and \(U_z-P_z<1\); the whole low-reverse tail must pay the displayed positive lower bound. This strengthens the unweighted existence of a low-reverse neighbour from MAXIMUM_ROW_DELETION.md.

The exact integer replay enumerates 300,903 choices of weighted cover, root set, anchor set and threshold across 688 orientations. In 251,701 the anchors were not common outgoing neighbours. It checks the score of the selected induced deletion and the degree-only bound directly; 28,880 cases use a strictly fractional repair. The graph proof applies to arbitrary finite support. Run node verify_flexible_deletion.mjs.
