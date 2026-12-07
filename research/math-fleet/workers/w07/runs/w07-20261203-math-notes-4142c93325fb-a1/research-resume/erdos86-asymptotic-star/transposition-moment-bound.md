# A degree-moment bound from within-block coordinate transpositions

Partition the $n$ axes of a square-free subgraph $G\subset Q_n$ into $b$ nonempty blocks. Suppose first that $G$ is invariant under every permutation within each block. Write $X$ for the degree of a uniform vertex, $Y=X-n/2$, and $Y_+=\max(Y,0)$, $Y_-=\max(-Y,0)$. Then

$$\mathbb E Y_+^2\le bn/4,\qquad \mathbb E X\le n/2+\sqrt{bn}/2.$$

If $\mathbb EX\ge n/2$, then also

$$\mathbb E Y^2\le bn/4+n\sqrt{bn}/4.$$

In particular, $b=o(n)$ gives both the asymptotic half-density bound and, at mean at least $n/2$, the requested $o(n^2)$ centered degree moment. No optimality assumption is needed for this subclass.

**Proof.** At vertex $v$ let $w_B$ count one-bits in block $B$. If $i,j\in B$ are both retained at $v$ and $v_i\ne v_j$, the transposition of $i,j$ exchanges $v$ and $v^{ij}$ while fixing $v^i$ and $v^j$. The images of the retained edges complete their square. Thus the retained directions in $B$ all have the same bit at $v$, giving

$$Y_+(v)\le A(v)=\sum_B |w_B-|B|/2|.$$

Weighted Cauchy–Schwarz gives $A(v)^2\le n\sum_B(w_B-|B|/2)^2/|B|$. For uniform $v$, each $w_B$ is binomial with variance $|B|/4$. Thus $\mathbb E A^2\le nb/4$. The claimed upper mean follows from Cauchy–Schwarz. When $\mathbb E Y\ge0$, we have $\mathbb E Y_-\le\mathbb E Y_+$, and $Y_-\le n/2$. Hence $\mathbb E Y_-^2\le(n/2)\sqrt{\mathbb E Y_+^2}$, as needed.

## Approximate transposition invariance

Write $f_i(v)$ for the indicator of the $i$-edge at $v$. At each vertex, let $Z_B(v)$ count unordered unlike-bit pairs $i,j\in B$ where swapping the coordinates changes at least one of the two incident edge statuses. Equivalently, count pairs with $v_i\ne v_j$ and

$$ (f_i(v),f_j(v))\ne(f_j(v^{ij}),f_i(v^{ij})). $$

Define the normalized discrepancy $\eta=n^{-1}\sum_B \mathbb E Z_B/|B|$. For every graph as above,

$$\frac{\sqrt{\mathbb E Y_+^2}}{n}\le\frac12\sqrt{\frac bn}+\sqrt\eta.$$

In particular, $b=o(n)$ and $\eta=o(1)$ suffice. If additionally $\mathbb EX\ge n/2$ and the displayed right-hand side is $\rho$, then $\mathbb EY^2/n^2\le\rho^2+\rho/2$.

**Proof.** At a fixed $v$, let $r_0,r_1$ count retained axes of each bit in $B$. Every one of the $r_0r_1$ unlike-bit pairs of retained edges must change at least one status under its transposition, or it forms a full square. Consequently $r_0r_1\le Z_B(v)$. Since $\max(r_0,r_1)\le\max(w_B,|B|-w_B)$ and $\min(r_0,r_1)\le\sqrt{r_0r_1}$,

$$Y_+(v)\le A(v)+\sum_B\sqrt{Z_B(v)}.$$

Weighted Cauchy–Schwarz gives $(\sum_B\sqrt{Z_B})^2\le n\sum_B Z_B/|B|$. Taking $L^2$ norms and applying the triangle inequality proves the estimate. The negative-part bound from the first proof applies unchanged.

These estimates concern the edge data of each graph under its concrete transpositions. A law can be invariant under random coordinate relabelling even when its samples have large $\eta$. There is no deduction here that arbitrary dense star optima admit partitions with both $b=o(n)$ and $\eta=o(1)$. That would require an additional theorem.
