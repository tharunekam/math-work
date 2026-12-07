# A same-part Hessian forces completion charges on the other part

Use the normalized coefficient-eight square-cover reduction. Fix two distinct vertices \(i,j\) in part \(B\). Define \(x\) as the mass of vertices \(a\in A\) with \(i\to a\to j\), and \(y\) with \(j\to a\to i\). Put
\[
s=x+y,\qquad d=|x-y|=|U_i-U_j|.
\]
Let \(h_x,h_y\) be the masses in these two classes for which the path triple with \(i,j\) was selected as a missing face. The same-part Hessian bound (SECOND_ORDER.md / INCOMING_GRAM.md) gives
\[
8(h_x+h_y)\le 3s .
\tag{1}
\]
In the right side the actual distinguished active or wall mass may be smaller. All forms of (1) needed here follow by allowing the full distinguishing mass.

Each alternating square using this pair chooses one vertex of each path class. Removing those squares whose selected face uses both \(i,j\) leaves a rectangle of completion mass exactly \((x-h_x)(y-h_y)\). It must satisfy
\[
\boxed{16(x-h_x)(y-h_y)\ \ge\ (s+d)(s-4d)_+.}
\tag{2}
\]
Indeed for \(x\ge y\), \((x-h_x)(y-h_y)\ge xy-x(h_x+h_y)\). By (1) sixteen times the latter is at least \(16xy-6x(x+y)=(s+d)(s-4d)\). The rectangle mass is nonnegative. The case \(y\ge x\) interchanges the two classes.

Every square in that remaining rectangle has a selected AAB path. Each such path has completion mass at most \(U_t\le1+e_t\) at its sink \(t\in A\), where \(e_t=(U_t-1)_+\). Weight (2) by \(p_i p_j\) and sum over unordered pairs in any subset \(I\subset B\). A square has a unique unordered \(B\) pair. Stationarity and \(e_t r_t=0\) give the uniform upper bound
\[
\sum_{\{i,j\}\subset I}p_i p_j(s_{ij}+d_{ij})(s_{ij}-4d_{ij})_+
 \le 16M_{AAB}+12J_A .
\tag{3}
\]
Here \(J_A=\sum_{a\in A}p_a e_a I_a\); the unscaled sink-excess contribution is at most \(\sum_a p_a e_a M_a=3J_A/4\). When A has no excess, the second term vanishes. More strongly, if no AAB faces are present, every pair in B has \(s_{ij}\le4d_{ij}\) irrespective of excess, since its uncovered rectangle must be empty. Equal-outdegree B vertices then have identical outgoing neighbours on the positive support.

If \(I\) consists of the \(m\) strictly active B vertices, their outgoing sets cover all of A. Put \(\Omega=m-\sum_{i\in I}r_i-A\ge0\). For any pair \(i,j\in I\), the mass of their common outgoing neighbourhood is at most \(\Omega\): each vertex there is counted at least twice in the sum of outgoing masses and at least once in their union. Therefore
\[
s_{ij}\ge2-r_i-r_j-2\Omega
 \ge 2A-2m+2+r_i+r_j,\qquad d_{ij}=|r_i-r_j|.
\tag{4}
\]
One can replace \(s_{ij}\) in (3) by the nonnegative part of either lower bound in (4). In particular for four strictly active B vertices the simpler one is \(2A-6+r_i+r_j\). These statements are necessary local-minimum inequalities and apply regardless of the total numbers of inactive vertices.
