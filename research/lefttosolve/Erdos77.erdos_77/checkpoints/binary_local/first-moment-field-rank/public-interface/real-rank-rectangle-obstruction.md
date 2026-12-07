# A quadratic real-rank obstruction on Ramsey-critical graphs

Suppose $G$ and its complement are $K_k$-free and have $N$ vertices. A matrix $M$ over a field fits the graph when every off-diagonal entry is exactly its $0,1$ adjacency. Diagonal entries may be arbitrary. Put $r=\operatorname{rank}M$.

**Exceptional diagonal.** Write $M=AB$ with inner dimension $r$ and let $J$ be the all-ones matrix. Then $J-M$ factors through $r+1$ coordinates. The entrywise product $M\circ(J-M)$ is supported on the diagonal, with nonzero entry exactly where $M_{xx}\notin\{0,1\}$. As a restriction of the Kronecker product, it factors through $r(r+1)$ coordinates. Thus there are at most $r(r+1)$ exceptional vertices. On the complementary principal submatrix all entries are Boolean and rank stays at most $r$.

**Diagonal traces.** If $L$ constant-colour rectangles cover this submatrix, each diagonal trace $A_i\cap B_i$ induces a clique in $G$ or its complement. Their union covers the nonexceptional vertices. Consequently
\[
   N\ \le\ r(r+1)+(k-1)L.
\]
Covering only the diagonal suffices. A single large rectangle obtained from discrepancy need not meet the diagonal.

**Real field.** Sudakov and Tomon prove the deterministic communication bound $O(\sqrt{r'})$ for sign matrices of real rank $r'$. Converting a Boolean matrix of rank $r$ to its sign form gives $r'\le r+1$. A binary communication protocol of depth $d$ has at most $2^d$ monochromatic rectangular leaves, which cover its diagonal. These facts give an absolute $C$ such that
\[
  N\ \le\ r(r+1)+(k-1)\,2^{C\sqrt{r+1}}.
\]
At $N=R(k,k)-1$, the classical Erdős first-moment lower bound already gives $N\ge 2^{c k}$ for an absolute $c>0$ and all sufficiently large $k$. If $r\le a k^2$ with $a$ sufficiently small, both terms in the upper bound are eventually smaller than $2^{c k}/2$. Thus every off-diagonal real fit of every critical graph has $r=\Omega(k^2)$. This limits what an exact low-rank representation can establish about the Erdős 77 root. The constant and the uniform starting index are unspecified.

The two Lean modules state the field-independent exceptional-diagonal and rectangle-cover implications. They are staged for stock 4.33.1 checking. The communication theorem and resulting quadratic corollary above are a mathematical application of a published theorem. They have no Lean acceptance receipt in this packet.

B. Sudakov and I. Tomon, “Matrix discrepancy and the log-rank conjecture,” Mathematical Programming 212 (2025), 567–579. The introduction explains the relation between ordinary rank of the signed communication table and graph chromatic number. [Author preprint](https://arxiv.org/pdf/2311.18524).
