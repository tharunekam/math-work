# Paired-corner sparse halves near an active diagonal

Use the nine physical classes and hypotheses in [One-active-sign-halves.md](One-active-sign-halves.md). Write \(T=t_0\), \(p=t_1\), \(q=t_2\), \(J=p+q\), \(h=1/3-T-J>0\). Both the central matching diagonal \(P=(A_0,B_0)\) and the opposite internal pair \(Q=(X_1,X_2)\) contain an edge. The two other matching diagonals are empty. Write \(u=1/6-T\). The edge-degree constraints yield \(0\le u\le J/2\). All energies count unordered edges. The proofs below apply to fractional halves of ordinary or weighted graphs; standard pairwise transfers give a discrete floor-half in the ordinary graph.

## Select both passive corner classes of one index

Every \(z\in S=X_0\) misses at least \(h\) of the combined two \(P\)-sides. Indeed the two neighborhoods of \(z\) induce no matching edge, and every cover of the nonempty actual bipartite diagonal has mass at least \(h\): if some nonisolated vertex on one side is uncovered its at least \(h\) neighbors must all be covered, while if all nonisolated vertices of that side are covered they have mass at least \(h\). Also \(z\) has a \(Q\)-side on which its degree is at most \(D=1/3-2T=2u\), by the opposite-edge argument in [One-active-sign-halves.md](One-active-sign-halves.md).

Assign each \(z\) to such a \(Q\)-side. If the chosen \(Q\)-side is \(X_k\), write \(\lambda\) for the other passive mass. A half consisting of one entire \(P\)-side, all of \(X_k\), **both** passive corner classes of the other index (each of mass \(\lambda\)), and a subset of \(S\), needs exactly \(1/6-\lambda\) from \(S\). These two demands sum to \(|S|=1/3-J\), so one assigned column can supply its full demand, provided \(p,q\le1/6\). The two corners are an independent pair, and have no neighbors in \(S\) or \(X_k\). Either orientation of \(P\) costs at most \(T\lambda\) at the corners. The cheaper of the two orientations costs at most \((2T-h)/2\) per selected unit of \(S\) on average. Thus one physical half has unordered energy at most
\[
 B(\lambda,u)=T\lambda+(1/6-\lambda)(D+T-h/2)
 =1/72+J/12+u/12+\lambda(1/12-J/2-3u/2).
\]
For \(J\le1/18\) this last polynomial increases in both \(u\) and \(\lambda\) on \(0\le u\le J/2,\ 0\le\lambda\le J\). Hence
\[
 E\le1/72+5J/24-5J^2/4.
\]
All unequal profiles with \(J\le (25-\sqrt{185})/300\) are sparse.

## Orientation in the other direction

Put \(e=J/2,\ \delta=|p-q|/2,\ r=1/6-e,\ x=1/6+u-e\), so the \(Q\)-sides have masses \(x+\delta,x-\delta\). Every \(z\in S\) admits a \(P\)-side of degree at most \(T-h\), by the local nonisolated-degree bound used in the companion note. Choose the more populated \(P\)-sign row, then choose \(W\) of mass \(r=|S|/2\) in that row. Take the associated entire \(P\)-side, the two passive outer classes with the same \(P\) sign (both \(A\) or both \(B\)), \(W\), and one of the two \(Q\)-sides. All edges among the chosen corners, \(W\), and the \(P\)-side vanish except the edges between \(P\) and \(W\). Across both \(Q\)-orientations the mean corner cost is \(ex+\delta^2\). The sum of the two \(Q\)-degrees of each \(w\in W\) is at most \(x+\delta+D\), since one side costs at most \(D\). The two selections have masses \(1/2+\delta\) and \(1/2-\delta\). Delete \(\delta\) of \(W\) from the former. Add \(\delta\) from the remaining \(S\) to the latter, which costs at most \(\delta(T+x-\delta)\) and is possible when \(p,q\le1/6\).

For \(0\le e\le1/36,\ 0\le u\le e\), write
\[
 C=eT+r(1/12+u/2+e),\qquad
 H=ex+r(2e-2u+(x+2u)/2).
\]
The first construction costs at most \(C+\delta/12\): \(B(e\pm\delta,u)=C\pm\delta(1/12-e-3u/2)\). The second costs at most \(H+\delta(1/4-e)+\delta^2/2\) by the previous paragraph. Direct subtraction gives \(H-C=(1/6-3e)(e/2-u)\). The slopes of \(C,H\) in \(u\) are opposite, so their minimum is largest at \(u=e/2\). Combining the two physical choices supplies the uniform two-parameter bound
\[
 E\le1/72+7e/24-7e^2/4+\delta(1/4-e)+\delta^2/2.
\]
In particular when \(p=q\), every \(J\le(35-\sqrt{609})/210\) admits a sparse half.

## The exact rigidity boundary \(T=1/6\)

Here \(D=0\), so the genuine opposite internal pair is complete after removing isolates. A nonisolated vertex misses at most zero of the opposite side, so there are no isolates there. Any \(X_1\) vertex needs at least \(1/3-2p-x_2=x_2\) in \(S\), and any \(X_2\) vertex needs at least \(x_1\). These two neighborhoods are disjoint and \(x_1+x_2=|S|\). Fixing one vertex of each side proves that every vertex of a side sees precisely the same part of \(S\). Therefore **both** sign columns have their required central masses \(1/6-\lambda\). Choose \(\lambda=\min(p,q)\) when \(J\le1/6\). Then
\[
 E\le 1/72+J/12+\min(p,q)(1/12-J/2)
 \le 1/72+J/8-J^2/4.
\]
In particular every unequal profile at \(T=1/6\) with \(J\le(15-\sqrt{137})/60\) is sparse. The first bound here gives the full asymmetric criterion and improves as the smaller passive mass decreases.

The accompanying script checks incidence and polynomial identities with exact rational arithmetic and verifies the three threshold minimal polynomials.
