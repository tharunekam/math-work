# Bipartite internal phases and sparse halves with two or three active diagonals

Let a finite maximal triangle-free graph have minimum degree at least \(n/3\), a tight six-cycle of landmarks, and the nine physical classes \(A_i,B_i,X_i\). Normalize by \(n\), write \(|A_i|=|B_i|=t_i,\ s=\sum_i t_i,\ h=1/3-s>0,\ x_i=|X_i|=t_i+h\), and call \(i\) active if \(A_i\) and \(B_i\) share an edge. Energies below count unordered edges. The following two ranges have actual strictly sparse halves.

| Active indices | Range | Upper bound on half energy |
|---|---|---|
| Exactly two | \(s\le4/15\) | \(17/900\) |
| All three | \(s\le8/27\) | \(163/8748\) |

In fact the three-active range is impossible. In the two-active range the three outer masses must be equal. The direct energy estimates are given as well. By the previously established cover bounds, two active indices already entail \(s>1/4\) and three entail \(s>7/24\). The conclusions apply to unequal masses and arbitrary internal bipartite densities.

## Earlier structural inputs

Write \(m_i\) for the minimum vertex-cover mass of the actual diagonal between \(A_i,B_i\). Each vertex of \(X_i\) misses a cover among these two classes. The two endpoints of a diagonal edge have disjoint \(X_i\) neighborhoods. Their two diagonal degrees sum to at least \(t_i+h\); each is at most \(t_i\) minus the mass of the designated opposing landmark, which cannot be on such an edge. Thus every nonisolated vertex of the diagonal has diagonal degree strictly greater than \(h\), and \(m_i>h\) when active. Write \(q_i=h\) when active and \(q_i=0\) otherwise. Any vertex in \(X_i\) has total outer adjacency at most \(L_i=2t_i-q_i\).

For at least two active indices, the [ordered-cover budget](https://github.com/tharunekam/math-work/commit/43e77d580386d41977446511ac22ef7e79573561) gives \(\sum m_i\le\min_i x_i\), and the [physical pair rigidity](https://github.com/tharunekam/math-work/commit/4e9d2cecaea0b3388c156aac5593746ec554372c) gives all three pairs \(X_i,X_j\) nonempty and \(m_j+m_k\le1/3-2t_i\). Consequently, if the number of active indices is \(d\), then every \(t_i>(d-1)h\) and \(t_i<1/6\). The threshold order provides nested neighborhoods in each pair of different \(X\) phases. Indeed the active phases admit no tie with another phase. With at least two active phases there is at most one inactive phase, so all cross-phase adjacencies are given by a strict order comparison. Thus no bipartite subgraph on two \(X\) phases contains an induced matching of two edges.

## An odd cycle forces a weighted inequality

Write \(X=X_0\cup X_1\cup X_2\), \(w=|X|=1-2s\). Every vertex in \(X_i\) has degree at least \(1/3-L_i\) within \(X\). Suppose \(X\) has a shortest odd cycle of length \(2k+1\), \(k\ge2\). It has no chord. Any vertex outside the cycle sees at most two cycle vertices: among three or more consecutive-neighbor gaps, an odd gap has length at most \(2k-3\) since each of its two other gaps is at least two. This gap and the two incidence edges form a shorter odd cycle. A cycle vertex also sees exactly two of the cycle. Therefore the sum of the cycle vertices' internal degrees is at most \(2w\).

Each independent phase occurs at most \(k\) times on the cycle. If \(L_{(1)}\ge L_{(2)}\ge L_{(3)}\), its sum of outer upper bounds is at most \(kL_{(1)}+kL_{(2)}+L_{(3)}\). Since \(L_i\le1/3\), the degree inequality for any \(k\ge2\) implies the one for \(k=2\):
\[
 2\sum_i L_i-\min_i L_i \ \ge\ 5/3-2w=4s-1/3.
\]
In particular \(2dh+\min_i L_i>1/3\) implies that the induced graph on \(X\) is bipartite. With exactly two active phases and \(h\ge1/15\), \(\min L_i>h\), giving the required strict inequality. With all three active and \(h\ge1/27\), \(\min L_i>3h\), giving it again.

## A bipartite internal graph has four nonempty blocks

Fix a bipartition of \(X\). Any vertices of different phases and opposite bipartition sides are adjacent. Otherwise maximality would give a common neighbor. It cannot lie in \(X\) by bipartiteness, and no outer vertex is allowed to see two different \(X\) phases. At most one phase meets both sides: if two did, one vertex of each of their four side intersections would give a forbidden induced matching. There must be a split phase, as three single-sided phases give two phases with no edge. The two remaining phases lie on opposite sides, again by the nonempty-pairs condition. The internal graph is exactly the blowup of a four-vertex path having the two pieces of its split phase as its endpoints.

Let the split phase have outer mass \(c\). An endpoint block sees only one other pure phase, of outer mass \(t_\ell\). At that end, minimum degree gives \(2c-m_{\rm split}+t_\ell+h\ge1/3\), or \(c\ge m_{\rm split}+t_{\rm other}\). Applying this at both ends shows \(c\ge b+m_{\rm split}\), where \(a\le b\) are the two pure outer masses.

Set \(r=w/2=1/6+h\). The larger side of the bipartition has at least \(r\) mass and contains one whole pure phase, of outer mass \(t_\ell\in\{a,b\}\). Choose \(r\) from this independent side, giving first priority to that pure phase and then filling from the split phase. Add all of the \(A\) outer classes or all of the \(B\) outer classes. Either creates a half of mass \(r+s=1/2\). The mean vertical cost per chosen unit of phase \(i\), over the two outer choices, is at most \(t_i-q_i/2\) by the pointwise outer upper bound. There are no horizontal edges in either chosen side of this construction.

With **two active phases** and \(h\ge1/15\), a split active phase would force \(c\ge b+m_{\rm split}>b+h\). Since \(a,b>h\), this would imply \(s>4h\), contrary to \(s=1/3-h\le4h\). Thus the split phase is passive, both pure phases are active, and their edge gives \(c\le1/6-h\) by pair rigidity. At least \(\min(t_\ell+h,r)\ge2h\) of the selected internal mass is in an active pure phase, saving at least \(h/2\) per unit relative to the crude cost \(c\). The cheaper half therefore has
\[
 E\le rc-h^2\le(1/6+h)(1/6-h)-h^2\le17/900.
\]

With **three active phases** and \(1/27\le h<1/24\), one has \(a,b>2h,\ c\ge b+h\). The pure phase supplies at least \(\min(t_\ell+h,r)\ge3h\) of the half. Therefore
\[
 \begin{split}
 E &\le r(c-h/2)-3h(c-b)\\
 &\le (1/6-5h)c+11h/12-19h^2/2\\
 &\le 1/54+5h/12-67h^2/6.
 \end{split}
\]
The second line uses \(b\le1/3-3h-c\). The coefficient \(1/6-5h\) is negative; the third line uses \(c\ge(s+2h)/3=1/9+h/3\). The final quadratic decreases on \(h\ge1/27\), yielding \(163/8748\). Its gap to \(1/50\) is \(299/218700\).

The half constructions may split a class fractionally. For a uniform finite graph, sequential pairwise mass transfers among fractional vertices preserve the half mass and do not increase edge energy: the energy is concave along any such transfer. At most one fractional vertex remains; discarding it gives a floor-half. The accompanying exact replay enumerates the possible bipartite phase layouts, checks the incidence and feasibility inequalities on rational profiles, and checks the polynomial identities and endpoint constants.

## A five-cycle in each pure active phase forces equal masses

There is a further obstruction whenever \(h>0\) and the internal core is bipartite. For a pure active phase \(X_i\), let \(d_i\) be its common degree within \(X\); this is constant because the four blocks found above form a complete blowup of a path. Pick any matching edge \(a b\) between \(A_i,B_i\). Both endpoints have neighbors in \(X_i\), since they each need at least \(x_i=t_i+h\) local degree and the opposite matching side has mass \(t_i\). Choose one neighbor \(z\) of \(a\) and one \(y\) of \(b\). They are different by triangle-freeness. The designated landmark in \(A_i\) sees all of \(X_i\) and is isolated towards \(B_i\); denote it by \(a_0\). Then \(a,b,y,a_0,z\) is a genuine five-cycle.

Every vertex in the local triple \(A_i\cup B_i\cup X_i\) meets this five-cycle at most twice. The three outer cycle vertices each need local degree at least \(x_i\). The two internal vertices each need local degree at least \(1/3-d_i\). Summing and using the local mass \(3t_i+h\) gives
\[
 3(t_i+h)+2(1/3-d_i)\le 2(3t_i+h),
 \qquad d_i\ge 1/3-3t_i/2+h/2.
\]
This argument also works with nonconstant core degrees, with \(d_i\) replaced by the mean of the actual degrees of \(y,z\). In that generality, for any active edge \(ab\), at least one of its two entire \(X_i\)-neighborhoods is above this degree threshold, since any pair of vertices below the threshold would contradict the inequality. In particular the set of vertices above or at this threshold has positive mass at least \(h\).

If **both pure phases are active**, their degrees add to \(w\): each sees the other pure phase and the two possible neighborhoods in the split phase form its two complementary blocks. Thus \(1-2s\ge2/3-3(a+b)/2+h\), or equivalently \(3c\le s\). But \(c\ge\max(a,b)+m_{\rm split}\), so \(a=b=c=s/3\) and the split is passive. In the equality case every local vertex in either pure active triple meets its displayed five-cycle exactly twice. Its two neighbors on the cycle form a nonconsecutive pair, and their common cycle neighbor identifies one well-defined vertex of the five-cycle. This assignment is a graph homomorphism to \(C_5\): adjacent vertices cannot share a cycle neighbor, and the only disjoint pairs among the five nonconsecutive pairs correspond to adjacent cycle vertices.

Consequently a three-active core at \(h>0\) is necessarily nonbipartite, in particular **three active phases force \(s>8/27\)**. Exactly two active phases with \(s\le4/15\) force all three outer masses equal and the two pure active local triples both admit homomorphisms to \(C_5\).
