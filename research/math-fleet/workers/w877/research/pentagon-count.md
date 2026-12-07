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
