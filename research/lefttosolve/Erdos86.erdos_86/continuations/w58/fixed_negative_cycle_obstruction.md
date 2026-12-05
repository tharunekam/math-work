# A fixed six-dimensional obstruction on every super-half maximizing sequence

Use the cube signing $\sigma_i(x)=(-1)^{x_1+\cdots+x_{i-1}}$ on direction-$i$ edges. Every coordinate square has sign product $-1$. For $n\ge6$ let $b_6(H)$ be the fraction of six-dimensional coordinate faces containing a retained simple cycle of negative sign and length at most twelve. Write $P_n$ for the maximum square-free edge density and $P_*=\lim P_n$. The limit exists by restriction.

**Theorem.** If $P_*>1/2$, every sequence of square-free graphs $H_n$ with $p(H_n)\to P_*$ satisfies $\liminf b_6(H_n)>0$. Consequently $P_*=1/2$ is equivalent to the existence of a density-maximizing sequence with $b_6(H_n)\to0$. The same statements hold along any sequence of dimensions tending to infinity.

In fact two explicit cube patterns suffice. Let $r(H)$ be the probability that a random root and three distinct directions have all three spokes missing and all six sides of the surrounding rim present. Let $w(H)$ be the probability that a random square and four distinct additional directions have a three-edge detour around each of the four sides, in a fixed cyclic order with one designated new direction per side. If $P_*>1/2$, every such sequence satisfies $\liminf(r(H_n)+w(H_n))>0$. Conversely $P_*=1/2$ if and only if some maximizing sequence makes both of these probabilities tend to zero. These statistics use only labelled faces of dimensions three and six.

The argument applies to near-maximizers and uses the exact inequality for simultaneous addition in *free_edge_augmentation.md*. The conclusion is a reduction of the unrestricted conjecture. It gives no independent proof that the required near-maximizers exist.

## Adjacent conflicts around one vertex

Mark any set $T_n$ of missing edges of $H_n$. Assume it has positive lower density among all cube edges, and each marked edge has at most $\eta_n n$ three-edge witnesses with $\eta_n\to0$. For each vertex $x$, make a graph $L_x$ on its marked incident directions. Join $i$ and $j$ if the joint coordinate square has its other two edges retained.

For each fixed $r\ge2$, under the same near-maximizer hypothesis,
$$
 \liminf_{n\to\infty}\frac{\sum_x \#K_r(L_x)}{2^n\binom nr}>0.
$$
In particular a positive fraction of rooted triples have all three edges at their root marked and all six edges between the first and second distance levels retained. These six edges form a negative cycle.

We give the thinning argument. Consider a sequence of collections of $N_n$ graphs with at most $n$ vertices each, in which the total number of vertices is at least $cN_n n$ for a fixed $c>0$. If the total number of $r$-cliques is $o(N_n n^r)$, then, along a subsequence, there are induced subgraphs containing in total at least $c' N_n n$ vertices and only $o(N_n n^2)$ edges, for some $c'>0$.

For $r=2$ take all vertices. Otherwise pass to a subsequence on which the total edge count divided by $N_n n^2$ converges. If it tends to zero, take all vertices. If it has positive limit, a positive fraction, measured against $N_n n$, of all vertices have degree at least $\gamma n$ for some fixed $\gamma>0$. Summing the numbers of $(r-1)$-cliques in vertex neighborhoods counts every $r$-clique $r$ times. Thus all but $o(N_n n)$ vertices have at most $\epsilon_n n^{r-1}$ such neighborhood cliques for a suitable $\epsilon_n\to0$. A positive fraction of the groups contain a high-degree vertex meeting this second condition. Choose one per such group and replace the group by its neighborhood. Discard the other groups' vertices. The new family still contains a positive fraction of $N_n n$ vertices and has $o(N_n n^{r-1})$ cliques of order $r-1$. Apply the induction hypothesis.

Now suppose the claimed rooted clique fraction tends to zero along a subsequence. Apply the collection lemma to the groups $L_x$ at even vertices. Every marked cube edge has exactly one even endpoint, so the retained local labels define a new positive-density subset $T'_n$ of marked edges, having $o(2^n n^2)$ adjacent conflicts at even vertices. Next apply the same argument at odd vertices to $T'_n$. Restriction to a subset cannot create a new pair of conflicting marked edges at an even vertex; the other two square edges are tested in the original fixed graph $H_n$. We obtain a positive-density subset $T''_n$ with $o(2^n n^2)$ adjacent conflicts altogether. Each two-face with two adjacent marked vacancies and its other sides retained has precisely one common root. Thus $a(T''_n)\to0$ in the notation of *free_edge_augmentation.md*. This contradicts the near-maximizer consequence there, since all members still have sublinear witness counts.

## Six-dimensional localization

Let $v(H)$ be the fraction of empty two-faces. Write $X_i(x)=+1$ or $-1$ according as the incident direction-$i$ edge is retained or missing. The average of $X_i X_j$ over the four corners of a square is $+1$ for an empty square, $-1$ for a square with two opposite retained edges, and zero for the other square-free patterns. Jensen's inequality applied to $\sum_i X_i$ gives
$$
 v(H)\ \ge\ \frac{n(2p(H)-1)^2-1}{n-1}.
$$
In particular $P_*>1/2$ forces positive lower empty-square density on a maximizing sequence.

For fixed $\eta>0$ let $t_\eta$ be the fraction of all edges that are missing and have fewer than $\eta n$ witnesses. Sample a uniform two-face and four distinct further axes in order. An empty square having no low-witness side has probability at least $(\eta-3/n)_+^4$ of receiving a detour on the designated further axis for each of its four sides. Each witness axis is external to the original empty square, and at most three previously chosen axes must be avoided. The four replacements actually give a retained simple cycle of length twelve. The four original corners are distinct, and the two interior vertices of each detour lie in its own single-bit external layer, disjoint from the other three layers and from the original square. Each detour reverses the sign of the edge it replaces, so four detours preserve the negative product of the original square. This is exactly the event counted by $w(H)$, and it lies inside the sampled six-face. Since the chance that a random two-face has any low-witness side is at most $4t_\eta$,
$$
 b_6(H)\ \ge\ w(H)\ \ge\ (v(H)-4t_\eta)_+(\eta-3/n)_+^4 .
$$

If $w(H_n)\to0$ along a super-half maximizing subsequence, each fixed $\eta>0$ therefore has $\liminf t_\eta\ge \liminf v(H_n)/4>0$. By taking $\eta_n\to0$ sufficiently slowly, obtain a positive-density marked set satisfying the hypotheses of the rooted clique result. Its case $r=3$ gives a positive density of six-edge rims in three-faces. The coordinate word around such a rim is $ijkijk$ up to permutation and reversal. Three transpositions of distinct coordinates pair the equal letters, so the rim has negative sign. Thus $r(H_n)$ has positive lower limit on any subsequence with $w(H_n)\to0$. This proves the two-pattern assertion by contradiction. Averaging a uniformly chosen three-face inside a uniform six-face gives $b_6(H)\ge r(H)$, so it also proves the six-face claim.

Conversely, the graph containing exactly the positively signed edges meets no negative cycle and is square-free. Its density is $(n+1)/(2n)$ because the first direction is always positive and each other direction is positive on half its edges. This gives the required sequence when $P_*=1/2$.

The alternating Hamming-layer example illustrates why the clique statement alone does not imply super-half density. At every vertex all its missing spokes go to the same adjacent weight level. Every pair has the opposite two square edges in the other interface, so $L_x$ is complete on its missing directions. After adding a maximum matching on each missing interface as in *free_edge_augmentation.md*, this remains true, and every remaining vacancy has one or two detours. The fraction of rooted $r$-tuples giving marked cliques tends to $2^{-r}$ for fixed $r$. The normalized Hamming weight tends in probability to $1/2$, and the matching removes at most one incident missing edge at each vertex.

The six-face event can be tested from its labelled edge mask alone. Coordinate permutations and translations preserve the cycle sign, since both preserve square products and the squares generate the cube cycle space. Run `node fixed_negative_cycle_obstruction.js` and compare stdout with `fixed_negative_cycle_obstruction.json`. Across all 494,944 marked square-free three-cubes the replay counts 144,864 adjacent conflicts and 160 rooted marked triangles, checks the coordinate-sign product of every encoded rim, and verifies that the sum of neighborhood edge counts equals three times the number of triangles. It also tests the complete marked links of the rank-layer example through the eight-cube and verifies an explicit connected twelve-cycle in the six-cube with negative sign and the four prescribed detours. Further finite replays of detour localization and the restriction inequality accompany *saturated_signed_squares.md* and *free_edge_augmentation.md*. The thinning argument above is an ordinary mathematical proof.
