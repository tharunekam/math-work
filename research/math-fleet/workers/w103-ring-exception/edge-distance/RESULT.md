# Missing edges in matching lifts of finite abelian groups

Fix nonnegative offsets $a,b,c$, an integer $h\ge2$, and a lower bound $K$. There is an even $k\ge\max(K,2)$ with the following property for every $n,q,t$ satisfying

$$
(k+c+1)^2\le n<(k+c+3)^2,\qquad (k+1-a)q\le n\le(q+b)^2,\qquad k\le t\le q.
$$

Let $A$ be any abelian group of order $q$. Choose a separate endomorphism $T_i:A\to A$ for each row, arbitrary column labels $L_j\in A$, any row and column offsets $r_i,s_j\in A$, and a directed class relation of minimum outdegree at least $k$. An available cell $(i,j)$ prescribes all matching edges between $(i,x)$ and $(j,y)$ for which

$$
x+y=T_i(L_j)+r_i+s_j.
$$

Inject the $tq$ vertices into any simple quadrilateral-free graph on $n$ vertices. For each row $i$, count the directed prescribed edges missing from that graph as $M_i$. Then some $i$ satisfies

$$
(h-1)kq\le hM_i+(a+2c+5)q.
$$

The guaranteed missing proportion relative to $kq$ can approach one. When the class relation includes a diagonal cell, the count uses the ordered incidences in that cell. The Lean declaration is `Ramsey552.EdgeDistanceBand.uncovered`.

At the concrete square specialization $q=k+1$, $n=q^2$, all $q$ classes have a canonical placement. Choose every off-diagonal class cell. Each row now prescribes exactly $q(q-1)$ distinct edges incident to its class. The result gives $(h-1)(q-1)q\le hM_i+5q$ for some row of every such graph. The Lean declaration is `Ramsey552.SquareEdgeDistance.uncovered`.

Two factorial shifts force two different large prime divisors $p,v$ of every candidate order in a single band. Cauchy’s theorem supplies corresponding cyclic subgroups in every abelian group of order $q$. A subgroup of order $v$ bounds the number of values that the row maps can take on an element of order $p$. Several rows consequently agree there. For each such row pair, the difference of their maps has image size at most $q/p$.

For an individual edge, use the column class and its fiber coordinate as a pair $(j,y)$. For two agreeing rows there are at most $q(q/p)$ pairs occupied by both. One row coordinate and the difference of the two coordinates determine both row vertices, and a quadrilateral-free graph permits at most one common neighbor of that pair. Summing the pairwise intersections over a group of agreeing rows proves the stated inequality. The proof permits additional graph edges and places no conditions on the distribution of missing edges within a cell.

The finite sharpness theorem `Ramsey552.HomSharp.maximum` concerns orders $2p$ with $p$ an odd prime. The largest attainable minimum class degree is $p+1$ over all independently chosen row endomorphisms on all abelian groups of that order. Multiplication on the product of the fields of orders two and $p$ attains it.

To reproduce the kernel checks, place Lean 4.33.1 on the executable path and run `python3 reproduce.py`. The program verifies each source hash, compiles every module in a fresh directory, and prints the statements and axioms of every named declaration from an independent import. The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
