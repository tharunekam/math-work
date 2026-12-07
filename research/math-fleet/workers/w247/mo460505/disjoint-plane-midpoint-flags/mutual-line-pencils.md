# Reciprocity of physical line pencils

A Steiner triple system on 133 points in which every noncollinear triple generates a 13-point plane must contain at least **3,184,790 ordered reflected noncollinear triangles** between disjoint planes. At least **22,042 unordered pairs of planes** support a reflected triangle. If all planes are cyclic, the second lower bound rises to 22,310. These strengthen the [global two-pencil bounds](line-pencil-mark-counts.md).

## The two twelve-plane pencils

A window consists of a plane \(P\) and an exterior physical line \(x\) disjoint from it. Exactly \(m\le4\) lines of \(P\) are coplanar with \(x\), including \(b,c\) pairs of local types B and C. Call either type marked; the [local pair types](joint-profiles.md) are symmetric. A bad window has \(m=1,b=c=0\). Count a degree-one window at its exterior line or at its unique coplanar line, called its pivot.

For disjoint coplanar lines \(x,y\) in the unique plane \(Q\), join the twelve other planes through \(y\) to the twelve other planes through \(x\), by an edge whenever the planes intersect in a line. Each plane \(P\ne Q\) on \(y\) misses \(x\). Its degree is \(m(P,x)-1\). Every eligible line \(K\ne y\) in \(P\) determines the column plane on \(K,x\), which is different from \(Q\) because \(P\cap Q=y\). Conversely a shared line with such a column misses \(x\), is coplanar with \(x\), and differs from \(y\). Different shared lines cannot belong to the same column plane.

Write \(f_{xy}\) for the number of isolated vertices on the side through \(y\), and \(z_{xy}\) for the sum of \((\deg-1)_+\) on that side. Counting edges from both sides yields the exact identity
\[
 f_{xy}-f_{yx}=z_{xy}-z_{yx}. \tag{1}
\]
For fixed \(x\) use \(W_x,F_x\) for the exterior counts of all degree-one windows and of bad windows. Put hats on the corresponding pivot counts. Using the sign \(+1\) on marked partners and \(-1\) on unmarked partners, (1) gives
\[
 W_x-2F_x-(\widehat W_x-2\widehat F_x)\le S_x,\qquad
 S_x=\sum_{y\ {\rm marked}} z_{xy}+\sum_{y\ {\rm unmarked}}z_{yx}. \tag{2}
\]
Summing over \(x\), each ordered excess appears once by symmetry of the type, so \(\sum S_x=\sum_{P,x}m(m-2)_+\). For each exterior window with at least one marked partner, its contribution to the first sum in \(S_x\) is at least \((m-2)_+\).

## The two ten-line pencils at a fixed pivot

Let \(u_Q\) count the marked disjoint neighbors of \(x\) in an incident plane \(Q\). Of the 13 such planes, let \(t\) have \(u_Q\ge7\); let \(a,h\) respectively count \(u_Q=4,10\). The possible \(u_Q\) are \(1,4,7,10\). In the ten-by-ten graph on the disjoint neighbor lines of two incident planes \(Q,R\), the earlier two-pencil bound controls the sum of isolated vertices by \(2\min(u_Q,u_R)\), twice the isolated unmarked count, and the two excess-degree sums. Summing over plane pairs at this **same pivot** gives
\[
 \widehat W_x-2\widehat F_x\le156+6t(t-1)+G+E_x,\qquad
 G=3\{a(a-1)+2at+h(h-1)\}. \tag{3}
\]
Indeed the ordered sum of the minima has threshold counts \(13,a+t,t,h\) at levels \(1,4,7,10\), respectively. Their increments are \(1,3,3,3\). The ten-line graph row degrees are window degrees minus one; therefore \(\sum_x E_x=\sum_{P,x}m(m-2)_+\).

Let \(W_{j,x}\) count degree-\(j\) exterior windows, \(H_x=W_{3,x}+2W_{4,x}\), and let \(J_x\) be the part of \(H_x\) on windows with at least one marked partner. Thus \(0\le J_x\le H_x,S_x\). The fixed exterior margins from [the previous argument](line-pencil-mark-counts.md) give \(W_x=560-2W_{0,x}+H_x\). Each marked partner supplies at most twelve degree-one windows, and there are exactly \(13+6t+3(a+h)\) marked partners. Consequently
\[
 F_x+2W_{0,x}-H_x\ge404-72t-36(a+h).
\]
Combining (2), (3) and the same fixed margin gives a second inequality
\[
 2F_x+2W_{0,x}-H_x+E_x+S_x\ge404-6t(t-1)-G.
\]
The nonnegative quantity \(L_x=F_x+2W_{0,x}+(E_x+S_x-J_x)/2\) is at least the first displayed right-hand side and at least half the second. In the degree-one/two all-cyclic relaxation this says \(F_x\ge\max(0,404-72t,202-3t(t-1))\). The affine lower bound \(3F_x\ge846-94t\) touches that relaxation at \(t=3,9\).

For all local mixtures the following inequality holds:
\[
 3\max\big(0,\,2(404-72t-36(a+h)),\,404-6t(t-1)-G\big)+139a+79h
 \ \ge\ 1692-188t.
\]
The [integer checker](mutual-line-pencils.cjs) verifies the 560 possibilities \(0\le t\le13,\ 0\le a\le13-t,\ 0\le h\le t\). There are \(\ell=2926\) physical lines, \(\sum t=13\ell/2+5n,\ \sum a=7n,\ \sum h=3n\), where \(n\) counts noncyclic planes. Summing gives
\[
 235\ell\le1075n+\sum_{P,x}p,\qquad
 p=3{\bf1}_{\rm bad}+6{\bf1}_{m=0}+3m(m-2)_+
 -\tfrac32{\bf1}_{b+c>0}(m-2)_+.
\]

## Reflected triangles and supporting pairs

For the [two reflected-triangle residuals](line-pencil-mark-counts.md),
\[
 R_T=(m-2)(8m-12+4b-2c),\qquad R_U=(m-2)(8m-12+4b-4c),
\]
each of the 35 feasible integer profiles satisfies \(3R_T\ge4p-4c\) and \(3R_U\ge4p-15c\). Insert \(\sum c=240n\), the baseline sums \(8637552+2880n\) and \(8988672+1920n\), and the existing inequalities \(3N\ge\sum T,\ 442D\ge\sum T,\ 444D\ge\sum U\). The full \(\sum T\) is divisible by four. Keeping also the unadjusted baselines, [the output](mutual-line-pencils.json) gives the minima over all 1,464 mixtures. For ordered triangles the minimizing mixture has \(n=0\); for unordered supporting pairs it has \(n=167\).
