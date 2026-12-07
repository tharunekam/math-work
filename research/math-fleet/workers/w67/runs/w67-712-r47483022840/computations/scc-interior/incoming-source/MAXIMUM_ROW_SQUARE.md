# A stationary constraint at a maximum outgoing row

Normalize the threshold to one. Let v be a vertex in part A of globally maximum outgoing mass \(R\ge1\). Let O denote its outneighbours and I its opposite inneighbours. For \(w\ne v\) in A put \(A_w=\sum_{b\in O:b\to w}p_b\) and \(B_w=\sum_{z\in I:w\to z}p_z\). Write \(W=\sum_{w\ne v}p_w B_w=\sum_{z\in I}p_z(A-U_z)\), where A also denotes the total mass of the part. Put \(\Psi=\sum_{w\ne v}p_w A_w B_w\). This is the mass of all directed square completions at v, excluding v's own weight. Let \(M_0\) be the total mass of selected \(b\to w\to z\) with \(b\in O,z\in I\), and let \(\widehat m_v\) count all selected faces through v by their other two weight products. If \(A>p_v\), every weighted model satisfies
\[
 {W^2\over A-p_v}+R\sum_{z\in I}p_z I_z\ \le\Psi\le M_0+R\widehat m_v,\qquad
 I_z=\sum_{w\to z}p_w r_w,\quad r_w=(1-U_w)_+.
\tag{1}
\]

For the left inequality, \(A_w-B_w=R-U_w\ge Rr_w\). When \(U_w\le1\) the difference from \(Rr_w\) equals \((R-1)U_w\); otherwise use the global maximum. Multiply by \(p_wB_w\), interchange finite sums in the mixed term, and apply Cauchy to \(\sum p_w B_w^2\) over \(A\setminus\{v\}\). Vertex v has no outgoing edge into I, so the mixed term includes all contributors to \(I_z\).

For the right inequality each square \(v\to b\to w\to z\to v\) has a selected face. If its opposite face is selected, the square completion is counted in \(M_0\). Otherwise at least one face through v is selected. The completing mass of every such face is at most R, since any completion is an outneighbour of a fixed member of that face. Counting all faces through v gives an upper bound even when a square is counted more than once. The undivided version of (1) also covers \(A=p_v\), when there are no such squares.

At a stationary coefficient-eight violation the coordinate identity \(6I_z=3r_z^2+8\widehat m_z\) holds. Since \(r_v=0\), \(\widehat m_v=3I_v/4\). Each face in \(M_0\) contains exactly one I vertex. Moreover, each selected face through v with v as path middle or sink has exactly one I vertex, whereas a face with source v has none. Write \(m_v^{\rm src}\) for v's source marginal and \(D_I=\sum_{z\in I}p_z r_z^2\). The two collections of faces are disjoint. In particular (1) implies
\[
 {W^2\over A-p_v}+{R D_I\over2}
   +(4R/3-1)M_0
   +{4R\over3}\,p_v(\widehat m_v-m_v^{\rm src})\le {3R I_v\over4}.
\tag{2}
\]
Indeed \(\sum_{z\in I}p_z\widehat m_z\ge M_0+p_v(\widehat m_v-m_v^{\rm src})\) by summing each face once per I vertex. All four terms on the left of (2) are nonnegative. This is a necessary constraint at any positive stationary representative, irrespective of its support size; it is not an exclusion of every maximum-outgoing row.

Run node verify_incoming_source.mjs for the independent integer check of both parts of the undivided form of (1). The examples include ordinary non-stationary weights. Formula (2) is derived symbolically from (1) and coordinate stationarity.
