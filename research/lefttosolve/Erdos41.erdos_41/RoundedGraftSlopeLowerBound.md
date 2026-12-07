# Universal rounded grafts need dilations of almost the full cardinality power

Fix $h\ge2$ and put $k=h-1$. For every sufficiently large $m$ there is an $m$-site integer $B_h$ seed of diameter at most $m^{2h+2}$ for which **every** real $\lambda\in[1,c_hm^{2h-2}/\log m]$ has a two-site donor whose rounded image cannot be adjoined. The obstruction holds for any translation which places the two new sites beyond the old seed. Consequently the cardinality exponent $2h-2$ in the universal positive result is optimal. The upper and worst-case lower bounds differ by at most one logarithmic factor. [Upper bound and fixed explicit obstruction](UniversalRoundedPrefixGraft.md)

## The necessary circle spacing for each seed

For $\lambda\ge1$, $z\ge1$, every integer $d$ satisfying $|d-\lambda z|<1$ occurs as
$$\lfloor\lambda(x+z)\rfloor-\lfloor\lambda x\rfloor=d$$
for some $x\in\mathbb N_0$. The floor value is obtained at $x=0$. If $\lambda z$ is nonintegral, some successive increment of $\lfloor j\lambda z\rfloor$ is its ceiling, since otherwise telescoping would give limiting slope $\lfloor\lambda z\rfloor$. One can take $x$ to be the corresponding multiple of $z$. For a rational $\lambda=u/v$ the ceiling is attained already at $x=(v-1)z$.

The ceiling occurs for arbitrarily large multiples $x=jz$, since a tail consisting only of floor increments would again have the wrong limiting slope. For such an $x>hz$, the set $\{0,x,x+z\}$ is itself $B_h$: equal length-$h$ sums must use the same number of nonzero sites because the total $z$-parts differ by at most $hz<x$, and then the number of $x+z$ summands agrees. The floor case already uses the normalized donor $\{0,z\}$. Thus the obstruction also applies to donors required to start at zero. Each finite bad donor extends to an infinite $B_h$ donor by successively choosing a site larger than $h$ times the previous maximum. If an infinite critically bounded donor exists, the universal graft theorem applied first to the finite bad donor extends its sites to another critically bounded donor, so quantifying only over critically bounded donors gives the same conditional obstruction.

Thus two distinct true $k$-sums of the old seed cannot lie at distance less than 1 modulo $\lambda$ if all two-site donors are to be admissible. Otherwise their positive integer difference is realized by one donor site on each side, producing a nontrivial $h$-sum equality. Different old $k$-sums are distinct integers by $B_h$. Packing their residues on the circle of circumference $\lambda$ gives the universal necessary condition
$$\lambda\ge |kF|=\binom{m+h-2}{h-1}.$$
For one old $k$-sum this follows directly from $\lambda\ge1$. For two or more, sum the successive circle gaps, each at least 1.

## A random seed which obstructs a continuum of slopes

Take $m$ independent integers uniformly in $[1,N]$, with $N=m^{2h+2}$. The chance of any nontrivial collision between two length-$h$ index multisets is at most $m^{2h}/N$. For a fixed comparison one index has a nonzero coefficient; conditioning on all the other integers determines at most one value of this independent index. In particular the points are distinct and form a $B_h$ set with probability $1-O(m^{-2})$.

Partition $2kr$ of the indices into $2k$ labelled, disjoint pools of size $r=\lfloor m/(2k)\rfloor$. For each choice of one index per pool, take the sum in the first $k$ pools minus the sum in the other $k$. For a fixed $1\le\lambda\le N$, call the tuple successful if its signed sum has distance at most $1/4$ from $\lambda\mathbb Z$. Write $p$ for the success probability. The two unsigned half-sums are independent and identically distributed. Put their residues in $\lceil4\lambda\rceil$ equal circle bins. By Cauchy the chance they have the same bin is at least $1/\lceil4\lambda\rceil$, giving $p\ge1/(5\lambda)$.

Condition on all variables of a tuple except any single one. Success restricts its remaining integer to intervals of length $1/2$ with centers $\lambda$ apart. In $[1,N]$ at most $N/\lambda+3$ of these intervals occur, each containing at most one integer. The conditional chance of success is at most $4/\lambda$. The same bound applies to $p$.

Two tuple indicators are adjacent in a dependency graph exactly when they use a common index. Nonadjacent families involve disjoint collections of independent coordinates. Each tuple has at most $2kr^{2k-1}$ neighbours. For two distinct adjacent tuples, choose a pool where they selected different indices. Condition on everything except these two independent private coordinates. The joint chance of success is at most $16/\lambda^2$. If $X$ counts successes, the parameters in the Janson–Suen inequality therefore satisfy
$$\mu=\mathbb EX\ge r^{2k}/(5\lambda),\quad
\delta=\max_i\sum_{j\sim i}p_j\le8kr^{2k-1}/\lambda,\quad
\Delta=\sum_{\{i,j\}\ {\rm edge}}\mathbb E(X_iX_j)\le16kr^{4k-1}/\lambda^2.$$
The dependency-graph bound $\Pr(X=0)\le\exp[-\min(\mu/2,\mu/(6\delta),\mu^2/(8\Delta))]$ gives
$$\Pr(X=0)\le\exp[-c'_h\min(r^{2k}/\lambda,r)].$$
This bound holds for each real slope and needs no equidistribution assumption about its multiples. [Janson's correlation inequalities](https://www2.math.uu.se/~svantejs/papers/) · [Exact zero-count form, Fact 3](https://arxiv.org/pdf/1202.0840#page=7)

Choose $L=c_hm^{2k}/\log m$ and a mesh of $[1,L]$ of spacing at most $1/(8(kN+1))$. There are $O_h(NL)$ mesh points, a polynomial in $m$. With $c_h>0$ sufficiently small, the failure probability bound and union bound show that every mesh point has a successful tuple with probability $1-o(1)$. Intersect this event with the $B_h$ event above. Different half-tuples use different pools, so no signed sum $d$ of these successful tuples equals zero. Its absolute value is at least 1, and at most $kN$. Writing $|d-z\lambda_0|\le1/4$ for a mesh point gives $1\le|z|\le kN+1$. At a slope within one mesh spacing the error is therefore at most $3/8$. Its absolute signed old difference lies strictly within 1 of a positive multiple of that slope. Applying the two-site lemma supplies the required donor at each slope.

One may avoid the exponential dependency-graph inequality at the cost of a weaker denominator $(\log m)^{2h-2}$. In each batch of $2kr$ indices, the same first and second moment estimates give $\operatorname{Var} X\le\mu+32kr^{4k-1}/\lambda^2$. If $\lambda\le c_h r^{2k}$, Chebyshev bounds failure by $1/2$ for large $r$. Use independent batches of size comparable to $m/\log m$ and a sufficiently large multiple of $\log m$ batches to cover the same polynomial-size mesh.
