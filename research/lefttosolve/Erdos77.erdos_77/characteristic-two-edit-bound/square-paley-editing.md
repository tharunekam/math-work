# Exact graph editing in square Paley graphs

Let $q$ be any odd prime power. In $P(q^2)$ the minimum number of erroneous unordered pairs for an arbitrary directed rank-at-most-one fit, with free diagonal, over every field is
$$\boxed{(q^2-1)(2q^2-q)/8}.$$
The same binary clique mask realizes this minimum over every field. The parameter $q$ indexes the graph and is independent of the field of the fit. These are $(q+1,q+1)$-avoiders of order $q^2$. Their criticality is not required.

## All cardinalities on an affine plane

In any affine plane of order $q$, choose one or more directions as edge directions and let $d$ be the number of remaining directions. Join two distinct points exactly when their unique line has an edge direction. For $s=bq+t$, $0\le t<q$, the maximum number of induced edges on a set of size $s$ is precisely
$$\binom{s}{2}-d\big[q\binom b2+bt\big].$$
In each nonedge direction its $q$ lines partition the vertices. Across occupancies summing to $s$, the sum of binomial coefficients counting same-line pairs is at least $q\binom b2+bt$, with equality exactly when all line occupancies are $b$ or $b+1$. This follows by transferring a point from a part at least two larger than another. Every nonedge belongs to exactly one nonedge direction. To attain all lower bounds simultaneously, take $b$ complete parallel lines of an edge direction and $t$ arbitrary points on the next. Each nonedge line meets every complete line once and the partial line at most once. These choices nest for all $s$; the balanced-occupancy condition characterizes every maximizer. When there is a nonedge direction, complementing also gives the exact minimum number of edges $(q+1-d)[q\binom b2+bt]$.

For $P(q^2)$, the one-dimensional $\mathbb F_q$-subspaces of $\mathbb F_{q^2}$ are the affine directions. Nonzero base-field elements are squares in the quadratic extension, so each direction away from zero is purely squares or nonsquares. Each color has $(q+1)/2$ directions. The square-order Paley affine geometry and its subfield lines are classical; see [Brouwer et al., *Maximal cliques in the Paley graph of square order*](https://aeb.win.tue.nl/preprints/paleyclique-v2.pdf).

For size $s$ write $g(S)=2e(S)-\binom s2$ and put $\Phi(b)=qb(q-b)/2$. Substitution gives the exact maximum at each size
$$g_{\max}(bq+t)=\Phi(b)-bt+\binom t2.$$
As a quadratic in $t\in[0,q]$ it is strictly convex, with endpoint gains $\Phi(b),\Phi(b+1)$. Hence its global maximum is $q(q^2-1)/8$ and occurs only for $s=q(q\pm1)/2$. The graph has $q^2(q^2-1)/4$ edges. By the directed rank-one clique-support correspondence in [#494](https://github.com/tharunekam/math-work/pull/494), subtracting the gain gives the stated exact field-independent edit distance.

## More than one clique component

For target graphs consisting of at most $r\ge2$ clique components plus isolates, put $b=\lfloor q/r\rfloor$, $c=q\bmod r$. The optimum edit count is the original edge count minus
$$\frac q2\left[q^2-c(b+1)^2-(r-c)b^2\right].$$
The gains on disjoint target clique supports add. The gain of a set of $s$ vertices is bounded by the linear interpolation of $\Phi$ at $s/q$. Those linear pieces have decreasing unit increments $q(q-2j-1)/2$. Allocate at most $q$ mass among $r$ boxes. Their $q$ largest nonnegative available increments are obtained by balancing the boxes, using $c$ boxes of size $b+1$ and $r-c$ of size $b$. For $r\ge2$ these increments are nonnegative, allowing ties and a zero increment. This is also valid for $r>q$ by using empty boxes. Partition the $q$ parallel subfield lines accordingly; each group of lines supplies a disjoint support attaining the interpolation at its endpoint. This proves exact sparse cluster-editing costs. For unrestricted rank $r>1$ it supplies legitimate fitting upper bounds.

## Conference bound without an affine plane

Suppose an arbitrary graph on $Q=q^2$ vertices, $q$ odd, has sign matrix $C$ with $C\mathbf1=0$, $C^2=QI-J$. For an indicator $v=\mathbf1_S$, $s=|S|=bq+t$, put $y=Cv$, $w=v-(s/Q)\mathbf1$, $z=y-qw$. Then $\sum z_i=0$ and
$$g(S)=q s(1-s/Q)/2-\|z\|^2/(4q).$$
Since $y_i\equiv s-v_i\bmod 2$, every $z_i$ lies in $2\mathbb Z+t+t/q$. For a mean-zero list in $2\mathbb Z+\lambda$, $0\le\lambda<2$, its mean square is at least $\lambda(2-\lambda)$: sum the pointwise inequalities $(a-\lambda)(a-\lambda+2)\ge0$. Consequently $\|z\|^2\ge t(2q-t)$ for even $t$, and $\|z\|^2\ge q^2-t^2$ for odd $t$. The ordinary spectral cap exceeds the linear interpolation of $\Phi(b),\Phi(b+1)$ by exactly $t(q-t)/(2q)$. The sharpened upper bound is
$$g(S)\le(1-t/q)\Phi(b)+(t/q)\Phi(b+1)
-\frac1{4q}\begin{cases}t^2,&t\text{ even},\\(q-t)^2,&t\text{ odd}.\end{cases}$$
In particular the same $q(q^2-1)/8$ global gain cap holds without any affine plane. Equality requires $s=q(q\pm1)/2$ and $Cw=qw$. A single $q$-clique saturates the ordinary spectral bound at its size, so its centered indicator is a $+q$ eigenvector. Thus any square-order conference graph partitioning into $q$ such cliques attains the same rank-one and clique-component formulas. The related bordered Paley conference switching constructions are classical, e.g. [the square Paley regularization](https://doi.org/10.1002/jcd.21644).

The finite verifier builds the graphs over actual fields at $q=3,5,7,9,11,13,17$, including the tower from $\mathbb F_3$ through $\mathbb F_9$ to $\mathbb F_{81}$. It checks Gram matrices, nested optimal witnesses at every size, and the clique-component arithmetic. At sizes 9 and 25 it exhausts **512 and 33,554,432** subsets respectively. On 25 vertices there are 130 optimum masks of each size 10 and 15, with semilinear orbit sizes 30 and 100 at each size. On nine vertices there are six of each size 3 and 6.
