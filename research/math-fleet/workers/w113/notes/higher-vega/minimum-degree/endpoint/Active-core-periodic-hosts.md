# Phase-preserving reduction of the internal core to finite periodic words

Use the actual threshold word of the three internal phases in the maximal tight-six configuration. At least two true matching diagonals are active and \(h=1/3-\sum t_i>0\). As there is at most one passive phase and an active phase admits no cross-phase ties, this word represents **all** edges in the induced internal core. A later occurrence of phase \(i\) sees all earlier occurrences of \(i+1\), and an earlier occurrence sees all later occurrences of \(i-1\); phase indices are modulo three. The vertical incidences of individual vertices may differ. Every assertion here concerns the internal core.

## Dominated vertices and periodic words

For two occurrences of the same phase \(i\), moving later gains precisely the intervening \(i+1\) vertices and loses precisely the intervening \(i-1\) vertices. If only one of these phases occurs between them, the two neighborhoods are nested. Map the dominated vertex to the dominant one and delete the former; they have the same phase and are nonadjacent. In a weighted construction, assign its weight to the receiving vertex for subsequent lifting. This homomorphism works for the induced core, independently of the outside graph.

Repeat until no domination of this form remains. Any three consecutive remaining letters are now all distinct: a repeat at distance at most two would permit the preceding fold. Thus the reduced word has the form \(i,i+1,i+2,i,\ldots\) or \(i,i-1,i-2,i,\ldots\), including all shorter prefixes. Each fold deletes one position of the original word. In particular any subsequence of the reduced word still imposes all the **original** degree constraints.

## Seven descending guards

Write \(c_i\) for the original mass of phase \(i\) encountered before a position, \(m_i\) for the actual minimum diagonal cover, and \(z_i=c_i+t_{i-1}\). At an original phase \(i\) the degree constraint is \(c_{i+1}-c_{i-1}\ge m_i+t_{i+1}-t_i\), that is, \(z_{i+1}\ge z_{i-1}+m_i\). The coordinates \(z\) are nondecreasing through the word, starting at \(z_j=t_{j-1}\) and ending at \(z_j=1/3-t_{j+1}\).

If seven original positions form a descending subsequence \(i,i-1,i-2,i,i-1,i-2,i\), the guards chain in chronological order. The initial \(z_{i-1}\) is at least \(t_{i+1}\), the final \(z_{i+1}\) is at most \(1/3-t_{i-1}\), and the accumulated guard increments total \(2\sum_jm_j+m_i\). Hence
\[
       2\sum_jm_j+m_i\le 1/3-t_{i-1}-t_{i+1}=x_i.
\]
This argument permits arbitrary intervening original vertices.

* If all three diagonals are active, then all \(m_j>h\), and all \(x_i<1/6\) by the opposite-phase edge bound \(m_{i-1}+m_{i+1}\le1/3-2t_i\). Thus seven descending letters are impossible for \(h\ge1/42\).
* If precisely two are active, then \(\sum_jm_j>2h\). A passive start would require \(x_i>4h\) while \(x_i<1/6\); an active start would require \(x_i>5h\) while \(x_i<1/6+h/2\). Both are impossible when \(h\ge1/24\).

When seven descending letters are excluded, a decreasing periodic word has length at most six and an increasing one has length at most twelve, because its odd-numbered positions form a descending subsequence. These are explicit phase-preserving hosts even before any further folding of phases.

## Uncolored homomorphisms to the pentagon

In the full six-position decreasing host, two vertices are adjacent precisely when their positive position difference is \(1\bmod 3\). Map positions \(0,\ldots,5\) to \(0,1,2,3,4,0\) in the standard pentagon. In the twelve-position increasing host, edge differences are \(2\bmod3\); an explicit pentagon map in position order is \(0,1,4,0,3,4,2,3,1,2,0,1\). Every shorter reduced word inherits a map by restriction. Consequently the internal core is \(C_5\)-homomorphic for **all three active with \(s\le13/42\)** and **exactly two active with \(s\le7/24\)**. The homomorphism and a half-selector on this host must still be reconciled with the physical outer phases to infer a half for the full graph.

For any induced cycle of length at least five in a threshold-word graph, each of the three two-phase subgraphs is a bipartite graph of nested neighborhoods and maximum degree two. It has at most three edges, because four would force a four-cycle component. So an induced cycle has length at most nine. At length nine, each phase pair contributes three edges and each phase occurs three times, contradicting degree two of the first word vertex, which sees all occurrences of its predecessor phase. The only possible induced **odd** cycle lengths are therefore five and seven. The literal words inducing these two cycles are exactly the cyclic relabelings of \(02102\) and \(0120120\), as the independent checker exhaustively verifies.
