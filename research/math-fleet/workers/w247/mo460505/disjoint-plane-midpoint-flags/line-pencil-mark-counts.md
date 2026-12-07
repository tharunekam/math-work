# Two pencils on one physical line

In any Steiner triple system on 133 points whose noncollinear triples generate 13-point planes, at least **3,089,174 ordered reflected noncollinear triangles** occur between disjoint planes. At least **21,421 unordered disjoint plane pairs** support them. The estimates allow any mixture of the two local systems on thirteen points.

## Comparing two ten-line sets

For a physical plane \(P\) and a disjoint physical line \(M\), let \(m\) be the number of lines of \(P\) coplanar with \(M\). Let \(b,c\) count the pairs of types B and C in the [local midpoint census](joint-profiles.md), and count those types together as marked. Write \(W_j\) for the total number of choices with \(m=j\), and \(F\) for the choices with \(m=1,b+c=0\).

Fix a physical line \(L\) and two different planes \(Q,R\) on it. Make a bipartite graph on the ten lines of \(Q\) disjoint from \(L\) and the ten corresponding lines of \(R\); an edge means those lines are coplanar. For a line \(K\) on the \(Q\) side its degree is \(m(R,K)-1\). Indeed \(K\) is disjoint from \(R\), and \(L\) itself is already one line of \(R\) coplanar with \(K\). Another such line of \(R\) cannot meet \(L\), since its plane with \(K\) would then contain \(K\) and a point of \(L\), forcing it to be \(Q\).

Write \(u_Q\) for the number of marked pairs involving \(L\) among the ten disjoint lines of \(Q\). Let \(Z_Q\) be the number of isolated vertices on that side and \(A_Q\) the number of those with unmarked pair to \(L\). Then \(Z_Q\le u_Q+A_Q\). If \(\epsilon_Q=\sum(\deg-1)_+\) over that side and there are \(e\) edges, then \(Z_Q=10-e+\epsilon_Q\). Applying this on both sides gives
\[
 Z_Q+Z_R\le2\min(u_Q,u_R)+2(A_Q+A_R)+\epsilon_Q+\epsilon_R .
\]
For example when \(u_Q\le u_R\), use \(Z_R\le Z_Q+\epsilon_R\) and the bound on \(Z_Q\).

Sum over all unordered pairs of planes through every physical line \(L\). An isolated vertex counts a degree-one window exactly once, labeled by its only coplanar line. Each bad isolated vertex counts toward \(F\) once. A window with \(m\) incident pairs contributes \(m(m-2)_+\) to the last term, since any of its \(m\) lines can be distinguished. Consequently
\[
 W_1\le\sum_L\sum_{Q\ne R\text{ on }L}\min(u_Q,u_R)+2F+3W_3+8W_4.
\]

## Bounding the number of low-mark pencils

In a cyclic local plane, thirteen lines have \(u=1\) and thirteen have \(u=7\). In a noncyclic local plane the multiplicities at \(u=1,4,7,10\) are \(1,7,15,3\), respectively. These are the line profiles in [joint-profiles.md](joint-profiles.md). Replace \(u\) by \(v=7\) on lines with \(u\ge7\), and by \(v=1\) on all others. For a physical line \(L\), let \(t\) count its 13 planes with \(v=7\), and \(e_L=\sum_{Q\ni L}(u_Q-v_Q)\). There are \(\ell=2926\) physical lines and \(n\) noncyclic physical planes. Thus
\[
 \sum_L t=\tfrac{13}{2}\ell+5n,\qquad \sum_L e_L=30n.
\]
The sum of \(\min(v_Q,v_R)\) over ordered distinct planes through \(L\) is \(156+6t(t-1)\). Replacing \(v\) by \(u\) increases this sum by at most \(24e_L\), by adding the two nonnegative endpoint errors to each ordered term.

Now count windows with \(L\) as the *exterior* line. Exactly 1,060 planes miss \(L\): 403 meet it, by inclusion-exclusion on its three points. The total degree over the 1,060 is 1,560. There are 13 planes through \(L\), each providing ten disjoint coplanar partner lines, and each partner has twelve other planes through it, all disjoint from \(L\). Write \(W_{j,L},F_L\) for the restricted counts. The two elementary margins give
\[
 W_{1,L}=560-2W_{0,L}+W_{3,L}+2W_{4,L}.
\]
Each marked partner line supplies at most twelve marked degree-one windows. The total number of marked partners is \(13+6t+e_L\). Hence \(404-72t\le2W_{0,L}+F_L+12e_L\).

For \(t=0,\ldots,13\), direct integer evaluation gives
\[
 202(6-t)(13-t)\le39\max(404-72t,0).
\]
Use \(t(t-1)=18t-78+(6-t)(13-t)\) and sum the bounds above. After substituting \(W_1=560\ell-2W_0+W_3+2W_4\), the result is
\[
 17170\ell\le436W_0+319F+202W_3+606W_4+169380n. \tag{1}
\]
The coefficient on \(n\) comes from \(101\cdot108\cdot5+(101\cdot24+117\cdot12)\cdot30\).

## Reflected triangles and supporting pairs

For each ordered disjoint pair of planes let \(T=4E+2B-C-169\), using the local counts in [joint-profiles.md](joint-profiles.md). Let \(N\) be the total ordered reflected-triangle count and \(D\) the number of unordered supporting pairs. The previously established inequalities are \(3N\ge\sum T\), \(442D\ge\sum T\), and \(444D\ge\sum(T-C+1)\). The baseline sums are \(8{,}637{,}552+2880n\) and \(8{,}988{,}672+1920n\) respectively.

The window residuals above those two baselines are
\[
 R_T=(m-2)(8m-12+4b-2c),\qquad R_U=(m-2)(8m-12+4b-4c).
\]
Let \(p\) be 436 at \(m=0\), 319 at degree one of type A, 202 at \(m=3\), 606 at \(m=4\), and zero otherwise. For \(0\le b+c\le m\le4\),
\[
 319R_T\ge4p+1106\,1_{\{m=0,3\}},\qquad
 319R_U\ge4p-808\,1_{\{m=c=3\}}.
\]
The [three-line count](cross-center-flag-moments.md) gives \(W_0+W_3\ge1\). There are at most \(80n\) windows with \(m=c=3\), since the total of \(c\) is \(240n\). Moreover the full \(\sum T\) is divisible by four. The \(C\) term is \(2\sum mc\), and both \(\sum c=240n\) and \(\sum(m-1)c\) are even by the marked-edge count. The other terms are visibly divisible by four after summing over all \(1463\cdot240\) ordered plane pairs.

For each \(0\le n\le1463\), insert (1) into each residual inequality, keep also the old bounds, and apply the stated divisibilities. The smallest forced \(N\) is 3,089,174 at \(n=0\); the smallest forced \(D\) is 21,421 at \(n=265\). If every plane is cyclic, at least 21,664 unordered pairs support a flag. If every plane is noncyclic, the previous stronger endpoint of 29,075 persists. The [integer checker](line-pencil-mark-counts.cjs) verifies all local inequalities and all 1,464 choices of \(n\); its [output](line-pencil-mark-counts.json) records the exact minima. These are necessary incidence bounds in a hypothetical geometry.
