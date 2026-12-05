# Approximate block order and a weighted matching bound

Let the directions of a square-free \(G\subseteq Q_n\) be partitioned into ordered blocks \(B_1,\ldots,B_r\). Write \(k_b=|B_b|\) and \(K=\max_b k_b\). Put \(D(G)=2e(G)/2^n-n/2\) and \(u(G)=1-2\nu(G)/2^n\), where \(\nu\) is maximum matching size. For direction \(i\), let \(f_i(x)\) indicate the incident \(i\)-edge and \(I_{ij}=\Pr[f_i(x)\ne f_i(x+e_j)]\).

The following estimate applies even when old rows depend on later coordinates. With \(c=K/2\),
\[
 D(G)\le c(1-u(G))+
 \frac14\sum_b(k_b+c)\sum_{i\in B_1\cup\cdots\cup B_{b-1}}\sum_{j\in B_b} I_{ij}. \tag{1}
\]
For singleton blocks this gives \(D(G)\le(1-u(G))/2+(3/8)\sum_{i<j}I_{ij}\) in the chosen order. More generally the same estimate uses any \(c\ge0\) such that every possible new-coordinate fiber \(A\) in the construction satisfies \(D(A)\le c(1-u(A))\). This is where a stronger exact fiber theorem, for example one controlling dependency cycle rank, can enter.

## One block with nonidentical horizontal layers

Write a step as \(Q_m\times Q_k\), let \(N=2^m,\ b=2^k\), \(H_y\) be the old-coordinate layer at \(y\in Q_k\), and \(A_x\) the new-coordinate fiber at \(x\in Q_m\). Choose \(z\in Q_k\), fix a maximum matching \(M\) in \(H_z\), and let \(T\) be its unmatched sites. For \(e\in M\) let \(J_e=\{y:e\notin H_y\}\), and put \(L=(Nb)^{-1}\sum_{e\in M}|J_e|\).

If \(e=xx'\in M\), every edge common to \(A_x,A_{x'}\) meets \(J_e\), since two old copies of \(e\) and the two copies of the common edge would form a square. The common edges have density at most \(k|J_e|/(kb/2)=2|J_e|/b\) in \(Q_k\). Thus \(D(A_x)+D(A_{x'})\le2k|J_e|/b\). For the unmatched sites use the assumed fiber bound. Adding gives
\[
 N^{-1}\sum_xD(A_x)\le 2kL+(c/N)\sum_{x\in T}(1-u(A_x)).
\]
In each layer retain the matching edges of \(M\) that are present there. These partial copies and a maximum matching of \(A_x\) for every \(x\in T\) have disjoint endpoints. Hence
\[
 u(G)\le u(H_z)+2L-N^{-1}\sum_{x\in T}(1-u(A_x)).
\]
Combining proves \(N^{-1}\sum_xD(A_x)\le c(u(H_z)-u(G))+(2k+2c)L\).

Choose \(z\) uniformly. Bounding missing matching edges by all missing old-layer edges gives
\[
 \mathbb E_z L\le \frac{1}{N}\mathbb E_{z,y}|E(H_z)\setminus E(H_y)|
   =\tfrac12\sum_{i\text{ old}}\mathbb E_x\operatorname{Var}_{y}(f_i(x,y))
   \le\tfrac18\sum_{i\text{ old}}\sum_{j\text{ new}}I_{ij}.
\]
The middle identity counts each old edge at both endpoints. The last inequality is the cube Poincaré inequality: for a zero-one function, the sum of its coordinate flip probabilities is four times its sum of squared Walsh coefficients weighted by support size. Its variance is the unweighted sum over nonempty supports.

Finally \(D(G)=\mathbb E_y D(H_y)+N^{-1}\sum_xD(A_x)\). These inequalities prove the one-step version of (1). Iterate on successive prefixes while conditioning on the as-yet-unexposed coordinates. Their conditional influences average to the original \(I_{ij}\). The zero-dimensional seed has \(D=0,\ u=1\). To use the universal choice \(c=K/2\), let \(p_A\) be the edge density of a \(k\)-fiber. A largest one-direction matching covers a fraction at least \(p_A\) of its vertices, and \(k(p_A-1/2)\le(k/2)p_A\) since \(p_A\le1\). All bounds therefore apply to arbitrary square-free graphs with the stated error term.

If the blocks form a genuine topological order of the dependency components all backward influences vanish. Equation (1) also treats approximate orders with a nonzero discrepancy budget. It does not assert that every extremizer has a small budget.
