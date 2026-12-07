# Graph-dependent bound for one consecutive Ramsey jump

Write $R_k=R(k,k)$ and $D=R_k-1$. If $k\ge900$ and $5^kD\ge18^k$, the proposed finite consequence is $2R_{k+1}\le9R_k$. The contrapositive confines jumps larger than $9/2$ to indices with $D^{1/k}<18/5$. It is conditional on the actual Ramsey size at the smaller index.

Take a largest red clique $I$ in the red neighborhood of a vertex in a two-color $(k+1)$-avoider. For $t=\lfloor k/3\rfloor$, the weighted maximum-clique inequality bounds the number $L$ of outside vertices with at most $t$ missing red adjacencies by
\[
L2^{2(k-t)}\le3^{2k}.
\]
The Erdős–Szemerédi maximum-clique trace and the vertex-deletion argument follow the literature on dense Ramsey graphs, including Conlon–Fox–Sudakov and Wigderson, *Ramsey numbers upon vertex deletion*. The conditional level, constants and arithmetic cutoff specify this implementation.

Write $k=3t+r$, $0\le r<3$. For $t\ge300$, $2(t+1)125^t\le128^t$ by induction. Multiplication by $5^r\le8^r$ yields $2(t+1)5^k\le2^{k+2(k-t)}$. Consequently $2(t+1)L\le D$. The level also gives $D\ge2^k\ge2k(k+1)$, so $(t+1)(L+k)\le D$. For $H$ remaining vertices, incidence with $I$ gives $(t+1)H\le|I|D$. Since $|I|+1\le 3(t+1)$, the entire degree is at most $3D$ in both colors. The finite mixed-neighbor product then gives $2R_{k+1}\le9R_k$.

The statement restricts the speed of an excursion near a high normalized value. It does not establish that these high levels occur or that the sequence converges. The kernel status is recorded separately from the integer argument.