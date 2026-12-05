# Sequentially covering cube squares by coordinate replacement

For a square-free graph \(H\subseteq Q_n\), any ordering of \(n-1\) distinct directions gives a sequence of square-free graphs ending at a graph that meets every square. The allowed edge loss has an exact upper bound computable by bipartite matchings along the sequence.

## A single replacement

Fix direction \(i\). Its crossing sites form the \((n-1)\)-cube with parity classes \(U,V\). For a site edge, let \(L\) contain it when both its horizontal copies are present. Let \(Z\) contain it when both are absent. A new crossing set \(T\) preserves square-freeness exactly when it is independent in \(L\), and every mixed square is nonempty exactly when \(T\) meets every edge of \(Z\).

Orient \(L\) from \(U\) to \(V\), and \(Z\) from \(V\) to \(U\). Write \(R\) for the bipartite graph joining \(u\in U\) to \(v\in V\) whenever there is a directed path from \(u\) to \(v\). A feasible crossing assignment corresponds to a forward-closed vertex set \(S=(T\cap U)\cup(V\setminus T)\). Put \(A=S\cap U\). The odd vertices reached from \(A\) belong to \(S\), hence
\[
 |T|\le |V| + |A|-|N_R(A)|.
\]
Conversely the forward closure of any \(A\subseteq U\) contains exactly \(N_R(A)\) on the odd side and contains \(A\) on the even side. Taking maxima therefore gives equality in the variational formula. The deficiency form of Hall's theorem gives \(\max_A(|A|-|N_R(A)|)=|U|-\nu(R)\), where \(\nu\) denotes maximum matching cardinality. The best crossing set with every mixed face covered has size \(2^{n-1}-\nu(R)\). Without the coverage requirement, the best has size \(2^{n-1}-\nu(L)\) by bipartite matching and minimum vertex cover. Thus any current square-free crossing set may be replaced with an optimal covered one at an edge-count loss of at most \(\nu(R)-\nu(L)\).

## Covering the whole cube and bounding its density

After treating direction \(i\), every square using \(i\) has between one and three edges. At a later step in direction \(j\), squares not involving \(j\) keep their four edge indicators. All squares involving \(j\) have between one and three edges after that step, including every \((i,j)\) square. Consequently the property established for \(i\) persists. Every pair of directions contains at least one member of any fixed set of \(n-1\) directions, so the final graph \(H'\) has no empty or complete square.

Let \(R_t,L_t\) be recomputed in the current graph at each step. The edge loss of the entire sequence is at most \(B=\sum_t(\nu(R_t)-\nu(L_t))\). The verified finite bound in `EmptySquare.no_empty_square_bound` now yields, for every square-free \(H\) and \(n\ge2\),
\[
 \frac{e(H)}{n2^{n-1}}\le \frac12+\frac{1}{2\sqrt n}+\frac{B}{n2^{n-1}} .
\]
The statement holds for every order and every choice among optimal covered replacements. In particular a fixed positive density excess, in large dimension, forces a macroscopic cumulative matching penalty for every such normalization. An order and choice with sublinear relative cost (\(B=o(n2^{n-1})\)) along a sequence of edge maximizers would suffice for the original threshold. The estimate alone gives no such order or cost bound.

## Stopping early

If only \(n-k\) distinct directions have been treated, every remaining empty square uses two of the \(k\) untreated directions. There are at most \(\binom{k}{2}2^{n-2}\) such geometric squares, hence at most \(k(k-1)2^n\) rooted, ordered empty-square incidences. Applying the finite empty-square bound before the remaining replacements gives
\[
 \rho(H) \le \frac12+\frac{\sqrt{n+k(k-1)}}{2n}
              + \frac{\sum_{t=1}^{n-k}(\nu(R_t)-\nu(L_t))}{n2^{n-1}} .
\]
In particular a proof may leave \(o(n)\) directions untreated and still obtain the half limit if the accumulated matching penalty is \(o(n2^{n-1})\). The canonical facet-averaging theorem means that it suffices to establish this along an unbounded sequence of dimensions. For a prescribed finite precision, the displayed bound allows a larger explicit residual set. This estimate follows from the actual face incidences and does not assume independence between directions.

## Checks and limits of a greedy choice

`sequential_coverage.py` exhausts all 2,902 square-free subgraphs of \(Q_3\) and all six direction orders. It compares the matching prediction in each step with explicit crossing-subset enumeration, checks persistence after every replacement, and checks the final density and total loss bounds. All 17,412 trajectories have zero matching penalty in this dimension. In \(Q_5\), the 55-edge witness `0xb6df79ef7a97e95cbff4` has \((\nu(L),\nu(R))=(4,5)\) in direction zero: covering its mixed faces leaves at most 54 edges. In direction one the pair is \((6,6)\) and the covered replacement reaches the unrestricted optimum of 56. Positive individual penalties are therefore possible even one edge from a global maximum.
