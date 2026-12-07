# Real rank and erroneous unordered pairs

Fix an $N$-vertex graph avoiding a red and a blue $K_k$, a rank-$r$ matrix over a field, and an arbitrary diagonal. Write $e$ for the number of unordered pairs where at least one oriented matrix entry disagrees with the adjacency table. The finite error graph has an independent set $T$ satisfying
\[
   N^2\le |T|(N+2e).
\]
On $T$ the entries give an exact fit in both orientations. Its principal restriction has rank at most $r$. Removing at most $r(r+1)$ exceptional diagonal indices gives a Boolean matrix.

Assume that each binary principal restriction of the supplied matrix has its diagonal covered by at most $L$ monochromatic rectangles. Each diagonal trace is a monochromatic vertex subset of the original graph, of size at most $k-1$. Thus
\[
 N^2\ \le\ \bigl(r(r+1)+(k-1)L\bigr)(N+2e).
\]
Over the reals, the deterministic communication theorem of Sudakov and Tomon supplies $L\le 2^{C\sqrt{r+1}}$ with an absolute constant $C$. In particular, if $N=R(k,k)-1$ and $r=o(k^2)$, classical Erdős first-moment lower estimates force $N+2e\ge N^2/2^{o(k)}$. This gives an edit obstruction for every critically sized Ramsey graph, including matrices with arbitrary nonbinary errors and arbitrary diagonals. The external communication theorem is a cited input to the real corollary. The local Lean files target the finite hereditary implication with its cover hypothesis explicit.

[B. Sudakov and I. Tomon, Matrix discrepancy and the log-rank conjecture](https://arxiv.org/pdf/2311.18524).
