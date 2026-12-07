# Rank-one approximation of the Paley graph of order 17

A width-one scalar matrix over any field must disagree with the Paley graph of order 17 on at least 60 of its 136 unordered pairs. A pair counts whenever either matrix orientation differs from the symmetric binary adjacency. The diagonal can be chosen arbitrarily. The matrix of a clique on vertices `{0,1,2,4,6,8,9,10}`, with all remaining vertices isolated, attains 60 in every field.

For an arbitrary symmetric graph, write a rank-one matrix as `M[x,y]=f[x]g[y]`. Choosing the clique on vertices where both factors are nonzero preserves every correctly represented pair. This gives a common reduction to one-clique approximations in all characteristics.

For Paley17 the kernel checks the integer Gram matrix of the order-18 symmetric conference table. The nonnegative squared norm of the signed correlation vector minus four times the vertex sign vector implies $8z^TSz\le 561$. Here $S$ is the zero-diagonal sign table and $z$ assigns $1$ to the proposed clique and $-1$ outside it. Direct double counting gives $z^TSz=8(68-e)$, with $e$ the number of wrong unordered pairs. Integrality then yields $e\ge60$. The witness is checked by kernel reduction.

For a graph of order $n$ with zero signed row sums and a bordered signed table whose Gram matrix is $nI$, the same argument gives $16t(E-e)\le n(n+t^2)$ for every nonnegative integer $t$. Here $E$ is the edge count and $e$ counts errors of any width-one approximation over any field.

The final bridge derives the signed row sums and the entire Gram identity directly when $n=4b+1$, every vertex has degree $2b$, and two distinct vertices have $b-1$ or $b$ common neighbors according as they are adjacent or nonadjacent. This uses only elementary graph counts.

The manifest records all 21 source modules, their Git blobs and SHA-256 hashes, and 53 named axiom audits. The original raw logs and receipts for the nine new modules are adjacent to their sources. To reproduce the proof, run `python verify.py` with stock Lean 4.33.1 on PATH. The result concerns this finite graph and gives no value for the unrestricted normalized diagonal Ramsey limit.
