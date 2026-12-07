# Rank and edit cutoffs with the exact number of pivot vertices

Let $R_k$ be the diagonal Ramsey number. A maximum-order two-colour avoiding graph has $N=R_k-1$ vertices. Suppose a matrix over a field has rank $r$. Let $e$ count unordered pairs on which at least one orientation differs from the graph's $0,1$ adjacency. Diagonal entries are arbitrary. Earlier kernel-checked graph bounds give $N\le r+(k-1)2^r$ for an exact fit and $N^2\le(r+(k-1)2^r)(2e+N)$ for an approximate fit.

If $N\ge t+(k-1)2^t+1$, every exact fit has rank exceeding $t$. For a rank/error split $r+s\le t$ the maximum of $2^s(r+(k-1)2^r)$ is exactly $(k-1)2^t+\lfloor2^t/2\rfloor$. The inequality $2r\le 2^r$ gives the upper bound. When $t>0$, equality holds at $r=1,s=t-1$. At $t=0$, take $r=s=0$.

Apply Joel Spencer's symmetric local-lemma sufficient condition to these two orders. For every even $k=216,218,\ldots,244$, the rank cutoff satisfies the condition with the larger multiplier $11/4$ in place of $\exp(1)$. For every even $k=230,232,\ldots,244$, so does the edit cutoff. The staged dyadic theorem covers the remaining odd and larger $k$. The resulting global statements give rank at least $\lfloor k/2\rfloor$ for every $k\ge216$, and $N2^s<2e+N$ for every $r+s<\lfloor k/2\rfloor$ at $k\ge230$. The failing predecessor tests at 214 and 228 give the respective boundaries of these sufficient criteria.

The accompanying finite census tests $2\le k\le247$ using $27/10<\exp(1)<11/4$. Each row lists the clique order, largest passing nonnegative integer $t$ (or $-1$ if none pass), and $\lfloor k/2\rfloor-1-t$. An independent run of JavaScript BigInt checked 978 endpoint inequalities over the 492 rows. The graph adapters await strict Lean 4.33.1 replay. The Erdős 77 limit remains open.

Spencer, Joel. “Asymptotic lower bounds for Ramsey functions.” Discrete Mathematics 20 (1977), 69–76. [DOI](https://doi.org/10.1016/0012-365X(77)90044-9).
