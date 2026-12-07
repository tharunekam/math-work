# Counting pentagons above the three-halves order threshold

Let $G$ be a finite nonempty simple graph with no four-cycle, $n=|G|$, $a=\alpha(G)$, $R=n/a$ and $M=n^2/a^3$. All logarithms below are base two. Write $P_H(v)$ for the number of unoriented simple five-cycles of $H$ containing $v$. Triangles are allowed.

If $n\ge 2^{16}a^{3/2}$, some induced subgraph $H$ on at least $n/2$ vertices satisfies, simultaneously for every $v\in H$,
$$
P_H(v)\ \ge\ 2^{-56}\frac{R^4}{a}(\log R)^4\log M .
$$
In particular the total number of distinct pentagons of $G$ is at least
$$
2^{-59}\frac{n^5}{a^5}(\log(n/a))^4\log(n^2/a^3).
$$
This applies eventually along every sequence with $n/a^{3/2}\to\infty$. The local estimate below also applies closer to the threshold.

## Retaining vertices of large degree

In a four-cycle-free graph $J$ of order $s$ and maximum degree at most a real $D\ge2$,
$$
\alpha(J)\ \ge\ \frac{s\log D}{24D}.
$$
To verify this, take a uniformly random independent set $I$. At each vertex $v$, condition on $I$ outside the closed neighborhood of $v$. The $z$ available neighbors induce a matching and isolated vertices, as a two-edge path among neighbors would close a four-cycle through $v$. If they have $B$ independent subsets, the conditional probability of choosing $v$ is $1/(1+B)$, where $1\le B\le 2^z$. Given that $v$ is omitted, each available isolated vertex contributes $1/2$ in expectation and each available edge contributes $2/3$. Thus $\mathbb E|I\cap N(v)|\ge z/6$ under the original conditioning. If $z\le(\log D)/2$, the probability of choosing $v$ is at least $1/(1+\sqrt D)\ge(\log D)/(12D)$, using $\log D\le2\sqrt D$. Otherwise $\mathbb E|I\cap N(v)|/D\ge(\log D)/(12D)$. Sum the two nonnegative terms over all vertices and remove the conditioning. The sum is at most $2\mathbb E|I|$, giving the bound.

Assume $R\ge 2^{16}$ and put $h=\lfloor R\log R/1024\rfloor$. Repeatedly remove a single vertex of current degree less than $h$. The removed vertices induce a graph $K$ with fewer than $h|K|$ edges if $K$ is nonempty, by their deletion order. At least half its vertices have degree at most $4h$ in $K$. The induced graph on those vertices has independence number at most $a$. The displayed estimate with $D=4h$ gives
$$
|K|\le\frac{192ah}{\log(4h)}\le\frac{3n}{8}.
$$
Indeed $h\ge R\log R/2048$ and $4h\ge\sqrt R$ in this range. The surviving induced graph $H$ has minimum degree at least $h$ and order at least $5n/8$.

## Counting at each surviving vertex

Fix $v\in H$, and let $S$ be its exact distance-two sphere in $H$, of size $s$. A vertex of $S$ has a unique parent in $N_H(v)$ by four-cycle exclusion. Each parent has at most one other neighbor in $N_H(v)$ and has degree at least $h$. Hence
$$
s\ge d_H(v)(h-2)\ge h(h-2).
$$
Inside $S$, edges whose endpoints share a parent form a matching within each parent branch and contribute at most $s/2$ in total. Each remaining edge closes a pentagon through $v$ using the two distinct parents. Conversely, a pentagon has no chord in a four-cycle-free graph, so its edge opposite $v$ belongs to this second class. This is a bijection of unoriented cycles.

Suppose $s\ge3a$ and let $d$ be the average degree of $H[S]$. The independent vertices that occur before all their neighbors in a uniformly random vertex order have expected cardinality at least $s/(1+d)$ by convexity. Thus $d\ge s/a-1\ge2$. At least half of $S$ induces a graph of maximum degree at most $2d$. Applying the independent-set estimate there yields
$$
d\ge\frac{s\log(2d)}{96a}\ge\frac{s\log(s/a)}{96a}.
$$
Consequently $H[S]$ has $sd/2$ edges and at most $s/2$ lie in individual branches. Since $d\ge2$, at least half the edges join distinct branches. We obtain the local bound
$$
P_H(v)\ \ge\ \frac{s^2}{384a}\log(s/a).
$$
For any $R\ge 2^{16}$ with $u=h(h-2)\ge3a$, this gives at least $u^2\log(u/a)/(384a)$ pentagons through every vertex of the same $H$.

Under the stated hypothesis $M\ge2^{32}$ and $\log R\ge16$. Since $h\ge4$,
$$
u\ge \frac{h^2}{2}\ge 2^{-23}R^2(\log R)^2,\qquad
\frac{u}{a}\ge 2^{-15}M\ge\sqrt M\ge3.
$$
Substitution in the local bound proves the per-vertex estimate because $768\cdot2^{46}<2^{56}$. Summing its unrounded coefficient over at least $n/2$ vertices and dividing by five gives the global estimate because $7680\cdot2^{46}<2^{59}$.

A wider form retains the logarithms inside the final factor. Put $X=M(\log R)^2$. Whenever $R\ge2^{16}$ and $X\ge2^{46}$, the same estimate gives $u/a\ge2^{-23}X\ge\sqrt X$. Thus both displayed conclusions in the introduction hold with $\log X$ in place of $\log M$ under these wider asymptotic conditions. For example, if $n/a^{3/2}$ stays between two fixed positive constants while $a\to\infty$, the last factor has order $\log\log a$.

## Relation to W41

W41 already identified the exact distance-two branches with triangles present, the matching within each branch, and the bijection from cross-branch edges to pentagons. W41 also used the logarithmic independence bound on a sphere in its hierarchy of opposite-vertex sets, and proved a global logarithm-free count in a trimmed near-quadratic graph. Here the logarithmic bound first peels off fewer than half the vertices and then counts cross-branch edges at every retained vertex. The conclusions count pentagons and allow arbitrarily many of them to overlap. [Exact sphere with triangles](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/four-cycle-free-pentagon-hierarchy.md) · [Logarithmic hierarchy](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/logarithmic-pentagon-hierarchy.md) · [Global incidence and trimming](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/internally-supported-pentagon-edges.md)

## A power saving from a bound on the number of pentagons

Suppose $G$ has at most $K n^{5/2-\eta}$ pentagons, with $K\ge0$ and $\eta>0$. Put $A=\log_2(2a)$. For $0<\eta<5/6$, let $s=10/(5+2\eta)$, $u=(3/2+s)/2$ and $\gamma=(s-u)/s$. Then $3/2<u<s$ and
$$
n\le C_{K,\eta}(a/A)^s,\qquad
C_{K,\eta}=\max\left\{
2^{16}\left(1+\frac{1}{e\gamma\ln2}\right)^s,\quad
\left(\frac{2^{59}K}{(u-1)^4(2u-3)}\right)^{s/5}
\right\}.
$$
Indeed $A\le(1+1/(e\gamma\ln2))a^\gamma$, by maximizing $\ln x/x^\gamma$ for $x\ge1$. This proves the bound if $n\le2^{16}a^u$. Otherwise the first pentagon-count estimate applies, with $\log R\ge(u-1)A$ and $\log M\ge(2u-3)A$. Comparison with the hypothesized upper bound gives $n^{5/2+\eta} A^5\le 2^{59}Ka^5/((u-1)^4(2u-3))$.

For every $\eta\ge5/6$, the endpoint estimate is
$$
n\le \max\{2^{25},(2^{67}K)^{3/10}\}\,\frac{a^{3/2}}{\log_2(2a)} .
$$
It suffices to handle $n>2^{25}a^{3/2}/A$. The inequality above with $\gamma=1/4$ gives $A\le4a^{1/4}$. Consequently $R>2^{23}a^{1/4}\ge2^{16}$ and $\log R\ge A/4$. Also $X=(n^2/a^3)(\log R)^2>2^{50}/16=2^{46}$. The wider count is therefore at least $2^{-67}R^5A^4$, since $\log X\ge1$. At the same time $K n^{5/2-\eta}\le K n^{5/3}$. Comparing gives $n^{10/3}A^4\le2^{67}Ka^5$. Taking the $3/10$ power and using $A\ge1$ proves the bound, including for $a=1$.

## An induced configuration forced by the pentagon counts

Fix integers $2\le p\le q$. Form $F_{p,q}$ by replacing every edge of $K_{p,q}$ with a path of length three, using two new private vertices per edge. Add one vertex, the apex, adjacent to all $p+q$ original vertices and to none of the private vertices. If a four-cycle-free graph $G$ has no induced $F_{p,q}$, then
$$
n=O_{p,q}\!\left((a/\log_2(2a))^{\rho_p}\right),
\qquad \rho_p=\frac{2p+1}{p+1}=2-\frac1{p+1}.
$$
In particular, the absence of the 13-vertex $F_{2,2}$ gives exponent $5/3$, which also implies the exponent $20/11$ from counting all pentagons using a maximum-degree bound.

### Matchings between branches

Work in any induced subgraph $J$. Fix a vertex $v$ of degree $d$ and partition its exact distance-two sphere of size $m$ into branches $B_x$ indexed by $x\in N_J(v)$. Between any two branches $B_x,B_y$ the edges form a matching: a vertex with two neighbors in $B_y$ would share those two neighbors with $y$. Write $w_{xy}$ for the size of this matching. As proved above, $P_J(v)=\sum_{\{x,y\}} w_{xy}$. Call a parent pair heavy when $w_{xy}\ge 8pq$. Such parents cannot be adjacent, since their three-edge path through the two branches would close a four-cycle.

Suppose $v$ is not the apex of an induced $F_{p,q}$ in $J$. For any subset $D$ of parents, choose an independent subset of $D$ by retaining its isolated vertices and choosing a uniformly random endpoint independently from each edge of the matching $J[D]$. Every heavy pair in $D$ survives with probability at least $1/4$. On the chosen independent parents the graph of heavy pairs contains no $K_{p,q}$. Indeed, given such a biclique, realize its $pq$ pairs one at a time using their branch matchings. For the current pair $x,y$, each previously chosen private vertex rules out at most three matching edges: at most one by equality, and at most one through a neighbor in each of $B_x,B_y$. The latter bound follows from codegree at most one with the parent of that branch. There are at most $2(pq-1)$ earlier private vertices, so at least one edge of the current matching remains. The private vertices have unique parents, avoid the apex, and induce only their chosen matching edges. The parents are independent. These facts verify every adjacency and nonadjacency of the induced copy.

For completeness a $K_{p,q}$-free graph on $z\ge1$ vertices has at most $(p+(q-1)^{1/p})z^{2-1/p}$ edges. Count $p$-sets of neighbors with a marked common neighbor. If the degrees are $d_i$ with mean $\bar d$, then
$$
z\binom{\lfloor\bar d\rfloor}{p}\le\sum_i\binom{d_i}{p}
   \le(q-1)\binom{z}{p}.
$$
The lower bound is discrete convexity, since the successive differences of the binomial coefficients are nondecreasing. For $\bar d\ge2p$ multiply by $p!$ and bound each factor in the left binomial from below by $\bar d/2$. For $\bar d<2p$, there are fewer than $pz$ edges. Applying this estimate to the random independent parents and taking expectations, the number of heavy pairs inside *every* $D$ is at most $C|D|^{2-1/p}$ with $C=4(p+(q-1)^{1/p})$.

These unweighted counts already give an order estimate. Pairwise codegree at most one yields $\sum_x d_G(x)(d_G(x)-1)\le n(n-1)$, so at least $n/2$ vertices have degree at most $2\sqrt n+1$. Their induced graph $J$ has $N\ge n/2$ vertices and maximum degree $\Delta=O(\sqrt N)$. If $G$ excludes an induced $F_{p,q}$, each root in $J$ has $O_{p,q}(\Delta^{2-1/p})$ heavy pairs, each of load at most $\Delta$, and $O(\Delta^2)$ light pairs, each of load less than $8pq$. Summing at the roots and dividing by five gives $O_{p,q}(N^{5/2-1/(2p)})$ pentagons. The preceding sparse-pentagon bound with $\eta=1/(2p)$ gives order exponent $10p/(5p+1)$, or $20/11$ at $p=2$. The next estimate keeps the individual branch sizes and improves this exponent.

### Using the branch-size distribution

Put $D_j=\{x:|B_x|\ge j\}$ for $j\ge1$. Each matching has size at most the smaller of its branch sizes. Since $\sum_j|D_j|=m$ and each $|D_j|\le d$, the heavy pairs contribute at most
$$
\sum_{j\ge1}C|D_j|^{2-1/p}\le C d^{1-1/p}m .
$$
The light pairs contribute less than $8pq$ apiece and at most $8pq\,d^2$ altogether. Thus at every root without an induced copy
$$
P_J(v)\le 8pq\,d^2+C d^{1-1/p}m. \tag{1}
$$

To compare (1) with the local lower bound, write $A=\log_2(2a)$ and choose $u=(3/2+\rho_p)/2$. The case $n\le a^u$ satisfies the claim since $u<\rho_p$. For $n>a^u$ and sufficiently large $a$, the peeling above leaves one induced $H$ on at least $5n/8$ vertices with minimum degree $\delta\ge c_p(n/a)A$. At any vertex of degree $d$ in $H$ we have $m\ge d(\delta-2)$. Hence $m\ge3a$ and $\log_2(m/a)\ge c'_p A$, since $2u-3>0$. The local lower bound $P_H(v)\ge m^2\log_2(m/a)/(384a)$ exceeds $16pq\,d^2$ for sufficiently large $a$, uniformly in $v$: its ratio to $d^2$ is at least $(\delta-2)^2\log_2(m/a)/(384a)$ and tends to infinity. If even one $v$ is not such an apex, subtracting the light term in (1) gives
$$
(\delta-2)d^{1/p}\log_2(m/a)\le 768 C a.
$$
Because $d\ge\delta\ge4$, this yields $\delta^{1+1/p} A=O_{p,q}(a)$. Substitution of $\delta\ge c_p(n/a)A$ gives precisely $n=O_{p,q}((a/A)^{\rho_p})$. Small values of $a$ are covered by $n\le a(2a+1)$.

Consequently, above a sufficiently large constant multiple of $(a/A)^{\rho_p}$, every vertex of the same $H$ is the apex of an induced $F_{p,q}$. There are also at least $(n-C_{p,q}(a/A)^{\rho_p})/(1+p+q+2pq)$ vertex-disjoint induced copies in $G$ when this expression is positive. Delete the vertices of any copy and repeat until the remaining induced graph excludes $F_{p,q}$. Its independence number is at most $a$, and $a/\log_2(2a)$ is nondecreasing on the positive integers. W41's opposite-vertex star construction centers on a single edge. Here a prescribed bipartite family of branches at one vertex carries mutually compatible private paths. [W41's edge-centered induced construction](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/pentagon_global_incidence.md)

The roots can also be prescribed. Put $f=1+p+q+2pq$ and $\delta=\delta(H)$. After increasing the threshold constant $C_{p,q}$, every $v\in V(H)\setminus Z$ remains the apex of an induced $F_{p,q}$ in $H-Z$ whenever $|Z|\le\lfloor\delta/2\rfloor$. Indeed $H-Z$ has minimum degree $\delta'\ge\lceil\delta/2\rceil\ge(c_p/2)(n/a)A$ and independence number at most $a$. The same local comparison at $v$, with $m\ge d(\delta'-2)$, would give $(\delta')^{1+1/p}A=O_{p,q}(a)$ if $v$ were not an apex, contradicting $n>C_{p,q}(a/A)^{\rho_p}$ for the enlarged constant. The finitely many small values of $a$ are covered by $n\le a(2a+1)$. Now prescribe $t\ge1$ distinct roots in $H$ with $(t-1)f\le\lfloor\delta/2\rfloor$. At step $j$, remove the $j-1$ earlier copies and the $t-j$ future roots. Earlier copies avoided the current root, and at most $(j-1)f+(t-j)\le(t-1)f$ vertices are removed. Choosing a copy at the current root therefore gives vertex-disjoint induced copies at all $t$ prescribed roots. Alternatively, for one fixed root $v$, remove only the $f-1$ vertices other than $v$ from each earlier copy. This gives at least $1+\lfloor\lfloor\delta/2\rfloor/(f-1)\rfloor$ induced copies whose pairwise intersections are exactly $\{v\}$.
