# Every two-active graph with a bipartite internal core is the regular sixteen-site family

Assume the tight-six configuration of a finite maximal triangle-free graph at minimum degree \(n/3\). There are exactly two active matching diagonals and the induced graph on the nonempty internal phases is bipartite. Then the split phase is passive, and the [sixteen-site classification and exact energy law](Two-active-passive-split-sixteen.md) apply throughout the physical parameter interval. In particular a fractional half has energy at most \(1/64\). The conclusion includes \(h<0,\ h=0,\ h>0\).

We use two direct all-sign consequences of maximality and the degree floor. First, any vertex \(a\in A_i\) is nonadjacent to the designated opposite landmark in \(B_i\), and the only possible common-neighbor type is \(X_i\). Thus \(a\) has an \(X_i\)-neighbor, and likewise for \(B_i\). Second, every pair of internal phases is joined by an edge: if \(X_i\) and \(X_j\) were anticomplete then their vertices would respectively miss at least \(x_j+m_i,\ x_i+m_j\) among allowed neighbors. Their missing budgets are \(x_i,x_j\), contradicting \(m_i+m_j>0\). Here \(m_i\) is the true minimum cover mass of the outer diagonal and at least two phases are active. In each two-phase core pair the threshold word gives nested neighborhoods. Bipartiteness, nonempty cross-phase pairs, and maximality now force the four-block path as in [the bipartite-core argument](Bipartite-core-active-halves.md).

Suppose for contradiction the split phase is active, with outer mass \(c\). Write \(a\) for the passive pure outer mass and \(b\) for the active pure outer mass. Let \(y\) be the mass of the split block adjacent to the pure phase of outer mass \(b\); the other split block has mass \(z=c+h-y\) and sees the pure phase of outer mass \(a\). Write \(s=a+b+c\), so \(s+h=1/3\).

For a local matching edge \(vw\) in any phase of outer mass \(t\), take one adjacent internal vertex at either endpoint. They are distinct, and together with the designated landmark in the same outer class as \(v\), the four vertices form a local five-cycle. The cycle has three outer vertices needing local degree at least \(t+h\); each internal vertex of core degree \(d\) needs local degree at least \(1/3-d\). Every local vertex meets the five-cycle at most twice. Therefore the mean of the core degrees of the two chosen internal vertices satisfies
\[
                    \overline d \ge 1/3-3t/2+h/2 .
\]
This holds for any choices of the two internal neighbors.

In the pure active phase \(b\), every core vertex has degree \(d_b=a+h+y\). Applying the local inequality yields
\[
                    y\ge c-b/2+h/2=c-b+(b+h)/2>c-b .
\]
Any vertex in the other split block \(z\) has core degree \(a+h\), so it can miss at most \(2c+(a+h)-1/3=c-b\) outer mass. Consider an endpoint of a matching edge in the split phase. If all its internal neighbors belonged to the \(z\) block, its local degree requirement \(c+h\) would force horizontal degree at least \(c+h-z=y\). Its internal neighborhood is nonempty, and such a neighbor would miss every one of those horizontal neighbors. This contradicts the \(c-b\) budget. Hence both endpoints of every split matching edge have an internal neighbor in the \(y\) block.

Choose those two neighbors for one split matching edge. They both have core degree \(b+h\). Applying the local five-cycle inequality with \(t=c\) yields \(c\ge2a+h\). Meanwhile the two pure degrees add to \(1-2s\). The passive degree is at least \(1/3-2a\), and the active degree is at least \(1/3-3b/2+h/2\), giving \(c\le a+(b+h)/2\). Together these inequalities force \(b\ge2a+h\). Finally every member of the \(z\) block misses a cover of the active split diagonal, so \(c-b\ge m_c>0\). Substitution into the same upper bound on \(c\) gives \(b+2m_c\le2a+h\), a contradiction.

Thus the split phase is passive and both pure phases are active. The equality argument in the cited sixteen-site proof now gives the complete regular family without any sign restriction on \(h\). By its independently checked physical endpoint enumeration the exact half energy is \((18+6u-4u^2)/1296\) for \(u=36(s/3)-3\in[0,3]\).
