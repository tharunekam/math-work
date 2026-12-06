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

## Perturbing an ensemble whose physical counts are centred

Fix any even \(K\) and a specified tuple of \(K\) source copies. Write \(c_e\) for its physical counts and
\[
 L(x)=K^{-1}\sum_{e\ni x}|c_e-K/2|,\qquad
 \mu=\mathbb E_x L(x),\qquad B=\max_x L(x).
\]
If \(B\le1/2\) the original tuple already gives covered children by the four matching collections above. Otherwise assume \(0<\mu<1/2\). Let \(h(t,u)=t\log(t/u)-t+u\). At most \(Km\) input copies suffice whenever
\[
                    m>B n\log 2\,/\,h(1/2,\mu).                  \tag{2}
\]
Use \(m\) independent uniform translations of the entire specified tuple. At any physical root the new normalized absolute-load sum is at most the average of \(m\) independent copies of \(L(x)\) at uniform vertices. For a nonnegative random variable \(X\le B\) of mean \(\mu\), convexity on the interval gives
\(\mathbb E\exp(sX/B)\le\exp((\mu/B)(e^s-1))\). The upper tail of its sample average at \(t>\mu\) is at most \(\exp[-m h(t,\mu)/B]\). Apply this at \(t=1/2\) and sum over \(2^n\) roots. The resulting matchings realize every physical load and preserve coverage. If \(\mu=0\) one tuple suffices.

In particular, suppose there is a reference graph \(G\) with a tuple of \(K\) isometric copies having physical multiplicity \(K/2\) everywhere. Apply the identical tuple to \(H\). Let \(\delta\) be the fraction of edges in \(H\triangle G\), and \(\Delta\) its maximum degree. The pointwise triangle inequality gives \(B\le\Delta\) and averaging gives \(\mu\le n\delta\). For \(0<n\delta\le1/8\), (2) proves the covered packing bound
\[
 O\!\left(K\left[1+\frac{\Delta n}{\log(1/(n\delta))}\right]\right).
\]
The constants are absolute. An exponentially small perturbation of a fixed-size centred ensemble thus has an \(O(n)\) exact covered exchange even when all \(n\) incident edges can be changed at one vertex. It has a bounded-size exchange if its edit degree is bounded.

For comparison, suppose only the total physical load **on every square** of the reference tuple is \(2K\). Relative to the perturbed ensemble, the absolute discrepancy of this total divided by \(K\) lies in \([0,2]\) and has mean at most \(4\delta\) over geometric squares. Use independent uniform isometries of the tuple, now including axis permutations. The preceding exponential bound at \(t=1\) and a union bound over \(2^{n-2}\binom n2\) faces put all square totals in the necessary interval \([Km,3Km]\), with \(m=O(1+n/\log(1/\delta))\) for \(\delta\le1/16\). This last interval alone does not give a reassignment theorem. Exact middle totals suffice by *middle_face_loads.md*.

## How far a balanced graph can lie from every exactly centred tuple

For a size-\(K\) isometry tuple define \(Z_\ell(H)\) by averaging the absolute difference from \(1/2\) over physical edges for \(\ell=1\), or physical squares for \(\ell=4\). At a sampled motif take the original retained count over all \(K\ell\) pulled-back edge occurrences, divided by \(K\ell\). A change on an edge fraction \(\delta\) changes either functional by at most \(\delta\), uniformly over tuples, by transitivity and incidence counting.

There exist directionally balanced square-free graphs such that for every fixed \(\varepsilon>0\), all sufficiently large \(n\), **every tuple simultaneously** of size \(1\le K\le 2^{(1/2-\varepsilon)n}\) satisfies
\[
                   Z_1(H),Z_4(H) \ \ge\ 1/(25\sqrt K).          \tag{3}
\]
Consequently any graph \(G\) admitting \(K\) copies with middle load on every square, or on every physical edge, differs from \(H\) on at least this fraction of the edges. This obstruction includes reference graphs that are allowed to have full squares.

To prove it, take the independently vertex-switched odd graph described above. At each physical motif and fixed tuple the signed sum of its \(K\ell\) inputs is a bipartite quadratic Rademacher form whose weights are the positive multiplicities of distinct source edges times their fixed original signs. Opposite occurrences of the same edge always carry the same coefficient sign. Its variance is at least \(K\ell\) and its fourth moment is at most nine times its squared variance by the earlier two-shore calculation. Thus \(\mathbb E Z_\ell\ge1/(6\sqrt{K\ell})\ge1/(12\sqrt K)\).

Changing one of the \(2^n\) independent vertex signs changes only \(n\) edges, so either normalized \(Z_\ell\) changes by at most \(2/2^n\). The bounded differences inequality gives
\(\Pr[Z_\ell<1/(24\sqrt K)]\le\exp[-2^n/(1152K)]\). There are at most \((2^n n!)^K\) tuples of each size. Summing the error over the indicated sizes and both motif types gives a probability tending to zero. One may even make a single choice work up to \(K=\lfloor 2^{n/2}/n^2\rfloor\). Intersect this event with the established balancing-adjustment event above, which edits \(O(2^{-n/4})\) of the edges and yields exact directional balance while preserving square-freeness. That edit fraction is \(o(1/\sqrt K)\) uniformly in the given range, proving (3).

For exactly half-density graphs the order of the *mean load discrepancy* in (3) is sharp: \(K\) independent uniform isometries give mean \(Z_\ell\le1/(2\sqrt K)\) for either fixed motif separately, since one copy's normalized count is in \([0,1]\) and has mean \(1/2\). There is also a sharp comparison directly in the edit metric if the approximating graph may be arbitrary. Given any directionally balanced \(H\), let \(K=2^s\), \(1\le s\le n-1\), and take a uniform \(s\)-dimensional subspace of the even translations. Its orbits on the physical \(i\)-edges all have exactly \(K\) members. A random such orbit, with its uniform basepoint, has \(K\) uniform entries and all pairs of distinct entries are uniform without replacement among direction-\(i\) edges, by invariance under all linear basis changes on the even shore. Its occupancy hence has mean \(K/2\) and variance at most \(K/4\). Edit each orbit to have exactly \(K/2\) occupied edges. Averaging the required edit fraction gives at most \(1/(2\sqrt K)\), so some choice attains that bound. All translations in the chosen subspace now centre the graph exactly on every physical edge. This last approximation does not require the edited reference graph to remain square-free. It does not give a lower bound on the number of unrestricted covered children of a graph already covered.
