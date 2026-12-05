# Cut discrepancy and squares in the cube

Let \(H\subset Q_n\), \(n\ge2\). Write \(E=n2^{n-1}\) for the number of host edges, \(M=(n-1)2^{n-2}\) for the number of edges in one facet, and \(F=nM/2\) for the number of coordinate squares. All edges and squares are counted without orientation. Let \(C\) count completely retained squares, let \(\rho=e(H)/E\), and set \(\beta=2\rho-1\). Define the normalized one-sided induced discrepancy by
\[
 D=\frac1E\max_{U\subseteq V(Q_n)}\big(\rho e_Q(U)-e_H(U)\big).
\]
Here \(e_G(U)\) counts edges of \(G\) with both endpoints in \(U\). The empty set gives \(D\ge0\).

## Finite inequalities

For \(\rho\ge1/2\),
\[
 \frac CF\ \ge\ \beta^2-\frac{2n}{n-1}D-\frac{2\rho(1-\rho)}{n-1},
 \qquad
 \frac CF\ \ge\ \beta^2-\frac{4n}{n-1}D .
\]
In particular, every sequence of square-free cube subgraphs with \(D=o(1)\) satisfies \(\limsup\rho\le1/2\). At a fixed positive excess, the first inequality gives a macroscopic cut deficit on one of a specified family of cylinders.

## Exact identities

In direction \(i\), identify the two opposite facets with \(Q_{n-1}\). Let \(S_i\) be the transverse sites whose crossing edge is present, \(p_i=|S_i|/2^{n-1}\), \(U_i=S_i\times\{0,1\}\), and \(A_i=e_{Q_{n-1}}(S_i)\), \(K_i=e_{Q_{n-1}}(S_i^c)\). Let \(C_i\) count fully retained squares involving direction \(i\). Let \(B_i\) count squares having just the two opposite \(i\)-edges. Let \(h_i\) be the total number of horizontal retained edges in the two copies of \(S_i\). Each of the \(A_i\) transverse edges has zero, one or two retained copies, giving
\[
 h_i=A_i+C_i-B_i .
\]
Set \(d_i=\rho e_Q(U_i)-e_H(U_i)\) and \(d_i^{\rm hor}=2\rho A_i-h_i\). Thus \(d_i=d_i^{\rm hor}-(1-\rho)|S_i|\). Transverse regularity gives \(A_i-K_i=(2p_i-1)M\) by subtracting the two degree sums on \(S_i\) and its complement. Each present edge belongs to one direction. Consequently \(\sum_i |S_i|=\rho E\) and \(\sum_i p_i=n\rho\). Also \(\sum_i C_i=2C\) and \(\sum_i B_i=B\), the number of squares with exactly two opposite retained edges. With \(K=\sum_i K_i\), these observations yield
\[
\begin{aligned}
 2C+\sum_i d_i^{\rm hor}&=nM\beta^2+\beta K+B,\\
 2C+\sum_i d_i&=nM\beta^2+\beta K+B-\rho(1-\rho)E .
\end{aligned}
\]
These identities hold at every density. Each \(d_i\le ED\), while \(d_i^{\rm hor}\le2ED\) since it is the sum of the induced deficits on the two separate facet copies. For \(\beta\ge0\), dropping the nonnegative \(\beta K+B\) and using \(2F=nM\) proves both inequalities. The exact identity also indicates the remaining obstacle. In a square-free graph the average horizontal deficit contains the full positive square \(nM\beta^2\), so controlling it requires structure beyond the same face counts.

## An obstruction to bounding global discrepancy from square-freeness

Retain all edges whose lower endpoint has even Hamming weight, then fill one distinguished direction. This is W33's documented construction. Every square away from the distinguished direction has precisely its lower or upper adjacent pair. Every square involving that direction has three retained edges. Thus \(C=0\) and \(\rho=(n+1)/(2n)>1/2\).

Take \(U\) to consist of the vertices with Hamming weight \(1\) or \(2\bmod 4\). The host edges in \(U\) have lower weight \(1\bmod4\); precisely those in the distinguished direction are retained. By permutation symmetry \(e_H(U)=e_Q(U)/n\). Moreover \(e_Q(U)/E=\mathbb P(\operatorname{Bin}(n-1,1/2)=1\bmod4)\to1/4\) by the roots-of-unity filter. Therefore \(\liminf D\ge1/8\). Square-freeness and a positive finite surplus do not force globally vanishing \(D\). This example has a vanishing density surplus and does not exclude a stronger inequality specific to global optimizers.

## Independent finite check

Run `python3 -B check_cut_discrepancy.py`. The script enumerates all 16 labeled spanning subgraphs of \(Q_2\) and all 4,096 of \(Q_3\). For each graph it computes the full-square and opposite-pair counts directly on geometric faces, the closed crossing-pair count, and the actual deficits by induced vertex masks. It checks the exact full-deficit identity at every density. For the 11 and 2,510 graphs respectively of density at least one half, it computes the maximum discrepancy over all vertex subsets and verifies both inequalities with integer arithmetic. The square-free counts are 15 and 2,902. No root Lean verification is claimed.
