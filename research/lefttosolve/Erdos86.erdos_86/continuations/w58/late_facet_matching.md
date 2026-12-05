# A finite matching proof for upper facets with extra edges

Let $Q_k=\mathbb F_2^k$, with coordinates indexed from $1$. A tower starts with a fixed spanning square-free graph $A_m\subseteq Q_m$, $m\ge1$. The lower facet of $A_{k+1}$ is $A_k$, its upper facet is $B_k$, and its crossing edges may be any set preserving square-freeness. At each step choose a translation $t_k\in Q_k$. Translation of a graph by $t$ is denoted by a superscript $t$.

For $1\le i\le k$, let $h_{i,k}$ be the proportion of the $2^{k-1}$ edges in direction $i$ present in $A_k$. Define the one-sided loss

$$
\ell_i(k)=2^{-k}\big|\{e\in E(A_k^{t_k})\setminus E(B_k):\operatorname{dir}(e)=i\}\big|.
$$

**Theorem.** Suppose $\sum_{k\ge\max(m,i)}\ell_i(k)<\infty$ for each $i$. The limits $q_i=\lim_{k\to\infty}h_{i,k}$ then exist and $\limsup_{i\to\infty}q_i\le1/2$. If, in addition,

$$
E_N=\sum_{i=1}^N\sum_{k\ge N}\ell_i(k)=o(N),
$$

then $\limsup_N e(A_N)/(N2^{N-1})\le1/2$. In particular both conclusions hold if $A_k^{t_k}\subseteq B_k$ for all $k$, with arbitrary additional upper-facet edges.

## Directional densities and their limits

The horizontal edge counts in the two facets give $h_{i,k+1}\ge h_{i,k}-\ell_i(k)$. Adding the cumulative loss makes this a bounded nondecreasing sequence for each fixed direction. It follows that $q_i$ exists, with

$$
(h_{i,N}-q_i)_+\le\sum_{k\ge N}\ell_i(k).
$$

Once the assertion about $q_i$ is established, summing this inequality gives

$$
\frac{e(A_N)}{N2^{N-1}}=\frac1N\sum_{i=1}^Nh_{i,N}
\le\frac1N\sum_{i=1}^Nq_i+\frac{E_N}{N}.
$$

This proves the density conclusion. More generally, the same deduction applies whenever the actual sum of the positive overshoots on the left is $o(N)$.

## Retaining a finite collection of directions

Fix an anchor dimension $a\ge m$, a set $S\subseteq\{1,\ldots,a\}$, and a graph $G\subseteq A_a$ supported on directions in $S$. Define $P_a=\mathrm{id}:Q_a\to Q_a$, and recursively

$$
P_{k+1}(x,b)=P_k(x)+bP_k(t_k).
$$

Each $P_k$ is linear and fixes the first $a$ coordinate vectors. In each layer with the last $k-a$ bits fixed, the first $a$ bits project to a translate of $Q_a$. The ideal graph $\widehat G_k$ consists of the edges in directions in $S$ whose images under $P_k$ are in $G$. Write

$$
D_{a,N}(S)=\frac12\sum_{k=a}^{N-1}\sum_{i\in S}\ell_i(k).
$$

At most $2^ND_{a,N}(S)$ edges of $\widehat G_N$ are missing in $A_N$. At the anchor there are none. If the current number is $M$, the next lower facet has $M$ losses. The upper facet has at most $M+2^k\sum_{i\in S}\ell_i(k)$ losses, since its ideal graph is the translate of the lower ideal. Dividing by $2^{k+1}$ gives the induction.

For any spanning $L\subseteq Q_b$ define

$$
\sigma_v(L)=2^{-b}\alpha(L\cap L^v)-\tfrac12.
$$

This lies between zero and $1/2$, since either parity class is independent. The following estimate applies to the density of a direction at **any later stage**, after additions in upper facets have had time to affect it.

**Estimate.** Let $j\ge a$, set $i=j+1$, $u=P_j(t_j)$, and take $N\ge i$. Set $G'=A_N|_{S\cup\{i\}}$, where the restriction retains all vertices. For every $r\in Q_N$ with $P_N(r)=u$,

$$
\sigma_r(G')\ \le\
\sigma_u(G)-(h_{i,N}-\tfrac12)+4D_{a,N}(S). \tag{1}
$$

Write $Q_N=Q_j\times\mathbb F_2\times Y$, with the middle bit in direction $i$. For a linear map $L:Y\to Q_a$ the projection is $P_N(x,b,y)=P_j(x)+bu+L(y)$. Write $r=(s,c,z)$. The assumed projection gives $P_j(s)+L(z)=(1+c)u$.

For $y\in Y$, let $F_y$ be the graph on $Q_j$ with edges in $S$ projecting under $x\mapsto P_j(x)+L(y)$ into $G\cap G^u$. It consists of $2^{j-a}$ disjoint translated copies of the anchor intersection, so $\alpha(F_y)=2^{j-a}\alpha(G\cap G^u)=:\alpha_0$. Translation by $u$ fixes $G\cap G^u$. Consequently both middle-bit layers at $y$ contain the same ideal $F_y$ in the intersection with its $r$-translate. Translating $Q_j$ by $s$ carries $F_y$ onto $F_{y+z}$.

Let $T_y$ be the actual $i$-crossing sites in the fiber at $y$. A site edge of $F_y$ with both endpoints in $T_y$ must have at least one of its two ideal horizontal copies missing in $A_N$, by square-freeness. Each such missing copy belongs to one site edge in one fiber. Therefore

$$
\sum_{y\in Y}e_{F_y}(T_y)\le 2^N D_{a,N}(S).
$$

The same bound holds with $T_y$ replaced by $T_{y+z}+s$, by the preceding isomorphism. The actual common rungs in the $r$-intersection of the two graphs are exactly $T_y\cap(T_{y+z}+s)$.

Fix a maximum matching of $F_y$, with unmatched vertex set $U_y$. For any vertex set $I$ the number of matched vertices in $I$ is at most $\nu(F_y)+e_{F_y}(I)$, since a matching edge with both ends in $I$ uses one extra vertex. By bipartiteness and König's theorem,

$$
|U_y\setminus I|\le\alpha_0-|I|+e_{F_y}(I).
$$

Duplicate this matching in the two layers, then join every still-unmatched site in $T_y\cap(T_{y+z}+s)$ across its actual rung. In the graph with ideal horizontals, the independence number in this fiber is at most

$$
2^j+2\alpha_0-|T_y|-|T_{y+z}|+
e_{F_y}(T_y)+e_{F_y}(T_{y+z}+s).
$$

Indeed the uncovered sites in each layer are contained in the union of the two exceptional sets $U_y\setminus I$. Each matching edge covers two vertices, and an independent set uses at most one endpoint of each matching edge.

Across all fibers, at most $2^{N+1}D_{a,N}(S)$ ideal horizontal edges of the constructed matchings can fail in the actual common graph, accounting for $A_N$ and $A_N^r$ separately. Removing each such matching edge increases the independence bound by at most one. Summing the displayed fiber bound, using $\sum_y |T_y|=2^{N-1}h_{i,N}$, and dividing by $2^N$ yields (1). Two of the four units of $D_{a,N}(S)$ account for induced site edges and two account for losses of horizontal matching edges.

## Finite descent using mature directions

Suppose $q_i\ge1/2+\varepsilon$ for infinitely many $i$. Begin with $a=m$, $S=\varnothing$, and the empty graph $G$. Partition the future indices by the finite set of values $P_{i-1}(t_{i-1})\in Q_a$. One class $u$ contains infinitely many such indices. Maintain this infinite class and

$$
\sum_{k\ge a}\sum_{d\in S}\ell_d(k)<\varepsilon/8,
$$

which holds for the initial choice. Pick one high index $i=j+1>a$ in the class. Choose $N\ge i$ so late that $h_{i,N}\ge1/2+3\varepsilon/4$ and $\sum_{k\ge N}\sum_{d\in S\cup\{i\}}\ell_d(k)<\varepsilon/8$. The first follows by convergence of the chosen directional density. The second follows from summability in these finitely many directions. Only finitely many of the high indices are at most $N$.

With $G'=A_N|_{S\cup\{i\}}$, estimate (1) shows every $w$ over $u$ has $\sigma_w(G')\le\sigma_u(G)-\varepsilon/2$. Reanchor at $N$ with the tracked directions $S\cup\{i\}$. The new projection to $Q_N$ followed by $P_N$ agrees with the old projection at every later stage by its recursion. Thus the infinitely many remaining high indices in the old class split among finitely many new classes over $u$. Some new class remains infinite, so the argument can be repeated. Each refinement decreases a nonnegative quantity initially at most $1/2$ by at least $\varepsilon/2$. This contradiction proves the theorem.

This argument allows arbitrary choices of translations and crossing edges inside the stated hypotheses. It gives a bound for towers with controlled one-sided facet losses. An arbitrary sequence of square-free hypercube extremizers has yet to be shown to satisfy that hypothesis.

## Direct comparison of one anchor and its descendants

It suffices to measure the edges actually lost between two levels, even if the intermediate graphs underwent larger changes. For $a\ge\max(m,i)$ and $N\ge a$, define $L_i(a,N)$ as the count of direction-$i$ edges in the pullback of $A_a$ under $P_N:Q_N\to Q_a$ which are absent in $A_N$, divided by $2^N$. Here the pullback uses only old directions. In particular its direction-$i$ density is exactly $h_{i,a}$.

**Direct criterion.** Suppose that for every fixed $i$,

$$
\lim_{a\to\infty}\sup_{N\ge a}L_i(a,N)=0. \tag{2}
$$

Then $q_i$ exists for every $i$ and $\limsup_i q_i\le1/2$. If also

$$
\lim_{N\to\infty}\frac1N\sup_{M\ge N}\sum_{i=1}^N L_i(N,M)=0, \tag{3}
$$

then $\limsup_N e(A_N)/(N2^{N-1})\le1/2$.

The directional-density difference satisfies $h_{i,N}\ge h_{i,a}-2L_i(a,N)$. The factor two comes from the denominator $2^{N-1}$ for edges in one direction and the denominator $2^N$ for losses. Passing to a lower limit in $N$, and then to a subsequence of $a$ attaining the upper limit of $h_{i,a}$, proves convergence using (2).

In estimate (1), one can replace $D_{a,N}(S)$ by $\sum_{d\in S}L_d(a,N)$. Indeed the number of missing edges of $\widehat G_N$ is bounded by $2^N$ times this sum for any tracked $G\subseteq A_a$. This is the sole property of $D_{a,N}(S)$ used in the fiber estimate. Run the same finite descent, maintaining $\sup_{M\ge a}\sum_{d\in S}L_d(a,M)<\varepsilon/16$. After adding one direction to the finite set, (2) gives arbitrarily late new anchors satisfying this condition. The correction is then less than $\varepsilon/4$, preserving the decrease by at least $\varepsilon/2$.

Finally, for $M\ge N$ the sum of $(h_{i,N}-h_{i,M})_+$ over $i\le N$ is at most $2\sum_{i\le N}L_i(N,M)$. Passing to the limit in those finitely many directional densities and using (3) shows the mean positive overshoot tends to zero. The density conclusion follows by averaging the $q_i$. Both direct conditions follow from the earlier summation conditions because

$$
L_i(a,N)\le\tfrac12\sum_{k=a}^{N-1}\ell_i(k).
$$

## Finite replay

Run `python3 late_facet_replay.py` and compare stdout with `late_facet_replay.json`. The program enumerates every labelled square-free final graph on $Q_3$, every possible sequence of translations from each anchor dimension $a=1,2$, all subsets of the anchor directions, every possible later direction index, and every translate in the indicated projection class. Its independence numbers come from enumerating vertex subsets, independently of the matching proof. The integer comparisons test both the cumulative-loss estimate (1) and its stronger direct-loss form, including cases where the crossing density grows after the direction was introduced.
