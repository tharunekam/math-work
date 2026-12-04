# Legal placement sizes for a prescribed capture

Fix any live position with both colors present. Let \(F\) be its empty vertices, let \(E\) be the opponent's stone set and let \(\mathcal G\) be the connected groups of \(E\). Write \(L(G)\subseteq F\) for the initial liberties of \(G\). For any prescribed family \(\mathcal C\subseteq\mathcal G\) of groups to be captured, the cardinalities of legal placements capturing exactly \(\mathcal C\) form a single integer interval, possibly empty. Winning placements are included in this description, as the maximum-cardinality rule compares against them too.

Set \(U=F\setminus\bigcup_{G\in\mathcal C}L(G)\). Take the following collection of requirements on a set of residual holes \(H\subseteq U\).

- It must meet \(L(G)\) for every \(G\in\mathcal G\setminus\mathcal C\).
- It must meet every connected component of the complement of \(E\) that has no edge to a member of \(\mathcal C\).

The first condition says precisely that the remaining enemy groups survive, given that \(H\subseteq U\) suffices to capture every selected group. For the second condition, consider any component of the complement of \(E\). After placement, before capture, its vertices are friendly stones and holes. If it contains a hole, every friendly group in it can find a liberty by following a path toward a hole until the path first leaves that group. Otherwise the component is filled with friendly stones and is one group. It has a liberty after captures exactly when it borders a captured group. Removal of enemy stones cannot take a liberty from any friendly group. These observations show that the two conditions are necessary and sufficient.

If \(U\) misses a requirement, the interval is empty. Otherwise let \(\tau\) be the minimum size of a subset of \(U\) meeting all the requirements. Starting with such a subset, add arbitrary unused elements of \(U\) one at a time. The requirements continue to hold at every cardinality. The possible placement sizes are therefore exactly

\[
[\,|F|-|U|,\;|F|-\tau\,]\cap\mathbb Z.
\]

Taking the union of these intervals over all capture families recovers the complete legal-cardinality spectrum before imposing the allowance. Thus the missing cardinalities in the reachable 3 by 2 example occur between different capture families. [Example position](../RESEARCH.md)

A related cheap test needs no search over hitting sets. For any family of enemy groups, placing on the union of all of their original liberties is legal, even if additional enemy groups die as well. A complement component filled by this move had at least one empty vertex before it, since every old friendly group was live. The selected vertex touches a group that this move captures, giving the component a new liberty. All components retaining a hole already satisfy the liberty test. Consequently, for an actual shortfall with placement size \(m\) and deficit \(d\), no union of original enemy liberty sets has cardinality between \(m+1\) and \(m+d\) inclusive. In particular, when \(m\le d\), every surviving enemy group must initially have at least \(m+d+1\) liberties, since it retains at least \(d+1\) liberties at the end of the placement. [Residual-liberty bound](SHORT-CYCLES.md)
