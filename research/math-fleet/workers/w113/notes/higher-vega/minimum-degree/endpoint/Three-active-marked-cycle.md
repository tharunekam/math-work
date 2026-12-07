# A finite lower bound on the mass of three active diagonals

For a finite maximal triangle-free graph of minimum degree at least \(n/3\) in the tight six-landmark case, assume all three outer matching diagonals are active. Write \(t_i=|A_i|/n=|B_i|/n,\ s=\sum t_i,\ h=1/3-s>0\) and \(x_i=|X_i|/n=t_i+h\). Then
\[
                     s\ge {11\over36}+{7\over6n}.
\]
In particular three active diagonals are impossible for \(s\le 11/36\). If the graph is analyzed only with an infinitesimal positive landmark mass, the cutoff remains strict while the additive numerical term depends on its minimum atom.

## Three mandatory occurrences

Write \(m_i\) for the minimum weight of a cover of the nonempty bipartite graph \(A_i\)–\(B_i\). In an ordinary graph, both outer classes contain a designated landmark isolated toward the opposite matching class. Thus \(m_i\ge h+1/n\). The verified cover budget \(\sum m_i\le\min x_i\) and opposite-pair inequality \(m_{i-1}+m_{i+1}\le1/3-2t_i\) apply because all three pairs of internal phases contain edges. These inequalities are derived in the earlier active-diagonal notes.

In addition, take an actual diagonal edge \(ab\) in phase \(i\). Its two endpoint matching degrees sum to at least \(x_i=t_i+h\), since their \(X_i\) neighborhoods are disjoint and each endpoint requires local degree \(x_i\). Choose the endpoint with the greater matching degree. It has an \(X_i\) neighbor, since it needs local degree \(x_i>t_i\). That neighbor misses every opposite outer neighbor of the chosen endpoint. Consequently some actual occurrence in every phase misses at least \((t_i+h)/2\) vertical mass. Call one such occurrence the marked occurrence of its phase.

Use normalized variables \(u_i=t_i/h,\ e=1/(nh),\ U=\sum u_i\). The cover and pair inequalities imply
\[
              u_i\ge2+3e,\qquad 2u_i+1+2e\le U.
\]
At a threshold position, write \(c_j\) for normalized mass of earlier \(X_j\) vertices and use \(Z_j=(c_j+t_{j-1})/h\). Initially \(Z_j=u_{j-1}\); at the end \(Z_j=1+u_j+u_{j-1}\). The coordinates are nondecreasing. Every ordinary phase \(i\) position satisfies \(Z_{i+1}\ge Z_{i-1}+1+e\), since it misses a diagonal cover. At the marked phase \(i\) position one also has \(Z_{i+1}\ge Z_{i-1}+(u_i+1)/2\), using its actual vertical nonneighbors.

## The finite order census

The [bipartite-core exclusion](Bipartite-core-active-halves.md) shows that these three active phases give a nonbipartite internal graph. A shortest odd cycle in the core has length five or seven by the [two-phase nested-neighborhood argument](Active-core-periodic-hosts.md). Its word in the original threshold order, up to cyclic relabeling of phases, is either \(02102\) or \(0120120\). This last small enumeration is independently replayed in the companion periodic-host checker.

Interleave the three obligatory marked occurrences with the cycle occurrences. Each of the three distinct marks may stand in any of the available slots. This gives \(3!\binom{8}{3}=336\) orders for the five-cycle and \(3!\binom{10}{3}=720\) for the seven-cycle. If a mark and a cycle vertex coincide, repeat that position symbolically and use their two inequalities consecutively. No positive mass step is required between them. Positions omitted from the interleaving can only increase the \(Z\) coordinates.

For each order the accompanying verifier propagates every affine lower bound through each applicable coordinate inequality, starting with the three initial coordinates. Comparing every derived bound to its final-coordinate upper limit gives linear inequalities in \(u_0,u_1,u_2,e\). The certificate for that order combines at most four of these integer inequalities (also allowing the six cover/pair inequalities). In every one of the 1,056 cases it recovers
\[
               d(11-U)+k e\le0,\qquad d>0,\quad k\ge14d.
\]
The largest denominator \(d\) is 62. Thus \(s/h=U\ge11+14/(nh)\). Using \(h=1/3-s\) gives the asserted bound. This is a necessary condition on actual graphs. No realization of a threshold-order relaxation is assumed.

Run `python3 verify_three_active_marked_cycle.py` in this directory to enumerate all admissible orders afresh, check the provenance of every row, and recompute the certificate receipt entirely with integers.
