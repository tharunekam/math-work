# Exact exchanges by matchings with a degree-variance bound

Let $H$ be any half-density graph on the edges of $Q_n$. Write $D$ for its retained degree at a uniform vertex and $\sigma^2=\operatorname{Var}(D)$. A transverse parity row in direction $i$ is the parity of the coordinates outside $i$, with either choice of constant phase. In a graph with such a row in every direction, each square has two adjacent occupied edges. Adding a matching and deleting a matching keeps every square nonempty and incomplete. The two originally absent edges share a vertex, and so do the two originally present edges.

There is an exact exchange of $q=O(n^2+n\sigma^2)$ isometric copies of $H$ into $q$ children of this form. The exchange preserves the multiplicity of every physical edge. Each child is covered, square-free, and has density between $1/2-1/n$ and $1/2+1/n$. When $\sigma^2=O(n)$ the order $O(n^2)$ is sharp for this class of children, even starting with directionally balanced square-free graphs. The lower bound allows an arbitrary phase in every row of every child's starting parity template. It concerns exact multiplicity and permits no additional class of modifications.

## A uniform bound at every physical vertex

Choose $q$ independent uniform cube isometries, with $q$ even, and write $c_e$ for their edge multiplicities. Fix a vertex $x$ and signs $s_1,\ldots,s_n$. For one isometry let $X_i$ be the presence of the direction-$i$ edge at $x$ and put $Y=\sum_i s_i(X_i-1/2)$. The source vertex is uniform. Conditional on its degree $D=d$, the retained directions form a uniform $d$-subset. With $\bar s=n^{-1}\sum_i s_i$,
$$
 \mathbb E(Y\mid D=d)=(d-n/2)\bar s,\qquad
 \operatorname{Var}(Y\mid D=d)
   =\frac{d(n-d)}{n-1}(1-\bar s^2).
$$
Consequently $\mathbb EY=0$, $|Y|\le n/2$, and $\operatorname{Var}(Y)\le n^2/[4(n-1)]+\sigma^2$. Bernstein's inequality at level $q/2$ and a union bound over the $4^n$ vertex/sign pairs show that a sufficiently large even $q=O(n^2+n\sigma^2)$ yields
$$
 \max_x\sum_{e\ni x}|c_e-q/2|\le q/2.
$$

Start half the children at the full transverse parity graph and half at its complement. For each surplus edge use $c_e-q/2$ additions in the half originally omitting it. For a deficit use $q/2-c_e$ deletions in the half retaining it. In each of the four collections, the multigraph of required edits has maximum degree at most $q/2$. It is bipartite. A proper $q/2$-edge coloring assigns those edits to children, with each child receiving at most one addition and one deletion at every vertex. The total multiplicity is exactly $c_e$. Each edit matching has at most $2^{n-1}$ edges, giving the density bound.

## A quadratic lower bound on the same low-variance sources

Use the random switching and small balancing adjustment in *one_flexible_row_complexity.md*. Start with any signing $\sigma_e\in\{-1,1\}$ having negative product on every square, give vertices independent fair signs $\xi_u$, and retain the positive switched signs $\sigma_{uv}\xi_u\xi_v$. Denote the result by $H_0$. All its squares have odd size.

Fix an ordered tuple of $q$ isometries and any row phases in $q$ starting parity templates. At physical root $x$, let $c_i$ be the source load at its direction-$i$ edge, and let $b_i$ be its load from the templates. The latter is completely specified by one integer per direction in $[0,q]$ counting its phases, and the transverse parity at $x$. Exact output using one addition matching and one deletion matching per child requires
$$
 \sum_i|c_i-b_i|\le 2q\quad\text{at every }x. \tag{1}
$$

For each $i$, gather the $q$ pulled-back source edges by their multiplicities $w_{uv}$. Then $S_i=2c_i-q$ is a bipartite signed quadratic Rademacher sum with positive integer weights summing to $q$. Its variance is $\sum w_{uv}^2\ge q$ and its fourth moment is at most nine times the squared variance. For the latter, expose the even signs and write $S_i=\sum_y L_y\xi_y$ over odd vertices. Conditional fourth moment is at most $3(\sum_y L_y^2)^2$. The triangle inequality in $L^2$ gives
$$
 \left\|\sum_y L_y^2\right\|_2
 \le\sum_y (\mathbb E L_y^4)^{1/2}
 \le\sqrt3\sum_{uy} w_{uy}^2.
$$
Moment interpolation gives $\mathbb E|S_i|\ge\sqrt q/3$. Each $S_i$ is symmetric, so centering instead at $2b_i-q$ can only increase expected absolute value. For $Z=\sum_i|2c_i-2b_i|$ we get $\mathbb EZ\ge n\sqrt q/3$ and $Z\le2nq$. Hence the event $Z\ge n\sqrt q/6$ has probability at least $1/(12\sqrt q)$, regardless of dependence between axes. For $q\le n^2/1024$ this event violates (1).

Each root test uses signs in the union of at most $q$ closed neighborhoods of size $n+1$. A source vertex is in at most $q(n+1)$ tests. Greedy selection gives at least $2^n/[1+q^2(n+1)^2]$ independent tests. The expected number violating (1) in this selection is $2^n/\operatorname{poly}(n)$, so a Bernoulli lower-tail estimate gives at least $2^{0.90n}$ witnesses except with probability $\exp[-2^n/\operatorname{poly}(n)]$. Union over all tuples of lengths up to $n^2/1024$ and all $(q+1)^n$ phase-count profiles preserves probability tending to one.

The balancing adjustment cited above changes at most $3n2^{n-1}2^{-n/4}$ physical edges of $H_0$ with probability tending to one and produces a directionally balanced square-free $H$. For completeness, mark each odd vertex with probability $2^{-n/4}$ and choose its sign to maximize its incident signed sum using the unchanged even signs. In every direction this raises expected density by order $2^{-n/4}/\sqrt n$. Bounded differences place all row densities in $[1/2,1/2+2^{-n/4}]$ simultaneously. Deleting the excess separately in each direction gives the stated bound. An edit can affect at most $2q$ root tests of any tuple. Thus every tuple and phase profile retains a violation after balancing.

Furthermore $\mathbb E(D_0-n/2)^2=n/4$ in every odd signing: the incident signed products for a pair of directions average to zero on each odd square. The balancing edits affect only an $O(n2^{-n/4})$ fraction of vertices, and $(D-n/2)^2\le n^2/4$ pointwise. Hence the final balanced graph has $\operatorname{Var}(D)=n/4+o(1)$. The arguments here and in *one_flexible_row_complexity.md* can be imposed on the same initial random switching before one shared adjustment. On those same graphs the matching construction has sharp order $n^2$ and the one-unrestricted-row construction has sharp order $n^3$.


## Positive vacancy and an exact two-copy exchange on the same hard family

The selector construction in *one_flexible_row_complexity.md* gives a stronger separation. Take $m$ to be the largest multiple of four strictly below $n$, and put $h=n-m\in\{1,2,3,4\}$. Of the $2^h$ selector layers, use independent random odd-square gauges on half and identical copies of the paired balanced quadratic seed on the other half. Use full transverse parity on each selector row. The odd layers can each be made exactly directionally balanced while retaining oddness by the reserved-star correction of the companion construction; its $\operatorname{poly}(n)2^{m/2}$ edits are smaller than the witness margin below. Alternatively the sparse deletion adjustment already suffices for the order-$n^2$ lower bound and changes the vacancy proportion by $o(1)$.

Here are the exact lower-bound details for the mixture. For a fixed isometry tuple, an average of $q/2$ pulled-back vertices at a uniform physical root lie in the random layers. Therefore at least one third of physical roots have at least $q/4$ such preimages, counting repetitions. At any such root with $k\ge q/4$ good preimages, all but at most $2h$ physical axes are mapped to main directions by at least $k/2$ of these isometries: the total number of selector incidences is $hk$. In the corresponding $S_i$, the random-gauge terms have positive total weight at least $q/8$, with deterministic contributions from all other terms. The conditional information fixed here consists only of the isometries, root and layers. The random gauge signs of every original even and odd main vertex are still independent, with separate signs in different random layers. Symmetry of the random part allows arbitrary deterministic shifts in the absolute-moment bound. We obtain $\mathbb EZ\ge(n-2h)\sqrt{q/8}/3$ on each of these roots. The same disjoint-neighborhood packing, perturbation bound and union over tuples and phase counts give failure for every $q\le c n^2$ with a sufficiently small absolute $c>0$.

Within a balanced odd layer the second main-degree moment about $m/2$ is $m/4$. In the paired seed its $X$-axis degree is exactly $m/4$, since the two rows in each $X$ pair are complements. Its $Y$-axis degree is either the Hamming weight on $m/2$ bits or its complement. Thus the second main-degree moment about $m/2$ is $m/8$. The bounded number of selector directions leaves total degree variance $O(n)$. The matching upper bound therefore remains quadratic.

In the exact odd-layer version the entire source has vacancy $m^2/[16n(n-1)]\to1/16$. Two unrestricted children suffice for *exact* physical coverage. Translate by the two coordinates of one paired $X$-pair, preserving selector values. In every paired layer this fixes its pair parities and flips the linear correction in the quadratic seed, so both $Y$-rows at any physical edge are complementary between the two parents. Replace the $Y$-rows on those layers in the children by opposite transverse parities. Leave all other rows as supplied by their respective parents. Every selector square is already protected by its parity row. The odd layers remain covered, and every main square of a paired layer is now covered and square-free. The input and both children retain exactly half of each direction. Thus the matching class may require order $n^2$ on graphs with positive limiting vacancy for which two unrestricted covered children suffice. The one-flexible-row lower bound from the companion note holds simultaneously on the same choices of random layers.

The executable verifies the conditional variance formula, the absolute-moment argument with all template centers on small bipartite graphs, and actual matching-color exchanges with reconstructed children and physical edge counts. These estimates leave general exchanges into arbitrary covered children open.
