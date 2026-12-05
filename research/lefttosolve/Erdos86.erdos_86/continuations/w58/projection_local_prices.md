# Directional projections and a uniform realization of local prices

Let $H$ be a square-free spanning edge subgraph of $Q_n$. Write $p_i$
for the density in direction $i$, $p=n^{-1}\sum_i p_i$ for the overall
edge density, and $v_{ij}$ and $o_{ij}$ for the proportions of empty
and opposite-two squares in the pair of directions $i,j$. Here $v$ and
$o$ denote their respective averages over unordered pairs.

## Exact deletion certificates

Fix real numbers $\lambda,c$ and put
\[
 q_m=\max_{G\subseteq Q_m,\ G\ {\rm square\!-\!free}}(p(G)-\lambda v(G)),
 \qquad R_m=m(q_m-c) \quad(m\ge2).
\]
Suppose $H$ attains $q_n$. Delete a set $J$ of directions, leaving
$m=n-|J|\ge2$. Write $T=\sum_{i<j}v_{ij}$ and let $T'$ be the same
sum over pairs disjoint from $J$. Among all $2^{|J|}$ resulting
$m$-dimensional facets take the mean $\Delta_J$ of the nonnegative
price deficits $q_m-(p(F)-\lambda v(F))$. Then
\[
 \sum_{i\in J}(p_i-c) =
 R_n-R_m+
 2\lambda\!\left(\frac{T}{n-1}-\frac{T'}{m-1}\right)+m\Delta_J .
\]
Indeed averages over the facets preserve every surviving row density
and every surviving direction-pair vacancy. Substitution gives the
identity. At $\lambda=0$, a record $R_n\ge R_m$ implies a nonnegative
surplus on every such deleted set. For a single deleted direction the
exact bound is $p_i\ge n q_n-(n-1)q_{n-1}$, irrespective of whether
$n$ is a record. At general price write $V_i=\sum_{j\ne i}v_{ij}$;
for $n\ge3$ the bound is
\[
 p_i-c\ \ge\ R_n-R_{n-1}
       +\frac{2\lambda}{n-2}
            \left(V_i-\frac{T}{n-1}\right).
\]
For the edge-only optimization the same deletion formula holds for
$m=1$ after omitting the terms involving vacancies.

If a record at zero price forces $p_i\ge c>1/2$ in every row, the
vacancy certificate is hereditary. On any set $S$ of $s\ge2$ rows,
the average of $v_{ij}-o_{ij}$ over its pairs is at least
\[
 \frac{s(2c-1)^2-1}{s-1}.
\]
To see this, write $X_i(x)=1$ or $-1$ according to whether the edge
at $x$ in direction $i$ is present. Averaging its four corner products
on a square gives $\mathbb E_x X_iX_j=v_{ij}-o_{ij}$. Jensen's inequality
for $(\sum_{i\in S}X_i)^2$ gives the claim. This bounds every sufficiently
large subset of directions. The following construction bounds individual
pairs simultaneously for near-maximizers.

## A finite uniformization inequality

For an ordered tuple $A$ of $r$ distinct directions and a vertex $x$,
let $H[x,A]$ be the labelled edge pattern of the rooted $r$-cube
spanned by $A$, using $x$ as the image of zero. Denote its law over a
uniform root by $\mu_A(H)$, and put $\mu(H)=\mathbb E_A\mu_A(H)$.
Write $e_r=r2^{r-1}$ for the number of edges of the $r$-cube. Its
set of possible labelled edge patterns has at most $2^{e_r}$ elements.

Choose integers $k\ge1,d\ge0$ with $k3^d\le n$. For every square-free
$H$ there exists a square-free $H'$ on the **same cube** such that for
all ordered $r$-tuples $A$ simultaneously,
\[
 \|\mu_A(H')-\mu(H)\|_{\rm TV}\le
 \varepsilon_{n,r}(k,d):=
 \min\!\left(1,\ e_r2^{-d}
  +\sqrt{\frac{\log 4+r\log n+2^{e_r}\log 2}{2^{k+1}}}\right).
\]
The conclusion for one $r$ also gives every smaller dimension by taking
marginals. The degrees satisfy the pointwise extremal bounds
\[
 d_{\min}(H)-k2^d \ \le\ d_{H'}(x)\ \le\ d_{\max}(H)
 \qquad(x\in Q_n).
\]

Partition the coordinates into $k$ disjoint blocks of size $3^d$ and
ignore the rest when forming the partition. Each block outputs the
recursive majority of three, applied to a depth-$d$ ternary tree with
one coordinate per leaf. Complementing every input complements its
output. The $k$ bits are independent and fair, so their joint values
partition the vertices into $2^k$ cells of equal size.

A specified leaf is pivotal with probability $2^{-d}$. At each level
its two sibling subtrees must have opposite outputs. Those pairs are
disjoint at different levels, and each pair consists of independent
fair bits. At every vertex a given majority gate can have at most two
pivotal children. Inductively the number of pivotal leaves in any
block is at most $2^d$. Consequently each vertex has at most $k2^d$
incident edges crossing cell boundaries, even at exceptional vertices.

Independently assign a uniformly random cube isometry to each cell.
Inside a cell copy the pullback of $H$ by its isometry. Delete every
edge crossing between cells. A full square in the new graph would have
all four vertices in a single cell and hence would be full in the same
copy of $H$. The degree inequalities follow by comparison at $x$ with
the isometric copy assigned to its cell.

Fix $A$. The fraction $\beta_A$ of roots for which $x+A$ spans more
than one cell is at most $e_r2^{-d}$ by the union bound on its edges.
Here $x+A$ denotes the entire subcube spanned by $A$ at $x$. For a
pattern event $B$, let $Z_C$ be the proportion of all roots whose
whole subcube lies in cell $C$ and whose copied pattern belongs to $B$.
Write $w_C$ for the proportion of roots satisfying just the first
condition. A random cube isometry sends every fixed rooted ordered
subcube to a uniformly random rooted ordered subcube. Therefore
$\mathbb E Z_C=w_C\mu(H)(B)$. The variables $Z_C$ are independent,
$0\le Z_C\le w_C\le2^{-k}$, and $\sum_C w_C=1-\beta_A$. Hoeffding's
inequality bounds the tail of their sum about its mean by
$2\exp(-2^{k+1}u^2)$. The boundary roots contribute a number between
zero and $\beta_A$, so their contribution to the discrepancy from the
target law is at most $\beta_A$. Union-bound over at most $n^r$
ordered tuples and $2^{2^{e_r}}$ pattern events with $u$ equal to the
square-root term in the display. With probability at least $1/2$ all
the inequalities hold. [Hoeffding, 1963, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830)

One may also draw the source graph independently in each cell from
any fixed law on square-free graphs. The same proof has target
$\mathbb E_H\mu(H)$ and uses the smallest minimum degree and largest
maximum degree among its sources. In particular convex combinations
of limiting pattern laws admit deterministic realizations. In particular,
start with any cube-isometry-invariant law on square-free graphs on the
countable cube, and sample its restriction to $Q_n$ in each cell. The
target pattern law in dimension $r$ is exactly its original $r$-cube
marginal. This gives a deterministic sequence realizing those rooted
marginals uniformly over direction tuples.

## Local prices and degree bands

For fixed $r$ and large $n$, take $k=\lceil2\log_2 n\rceil$ and
$d=\lfloor\log_3(n/k)\rfloor$. Then $\varepsilon_{n,r}=o(1)$ and
$k2^d=o(n)$. For any real function $f$ of an ordered rooted
$r$-cube, let
\[
 U_n=\max_H \mathbb E_{A,x} f(H[x,A]),\qquad
 L_n=\max_H \min_A\mathbb E_x f(H[x,A]).
\]
The maxima range over square-free graphs. Taking a maximizer for $U_n$
and applying the finite theorem yields
\[
 0\le U_n-L_n\le(\max f-\min f)\,\varepsilon_{n,r}(k,d).
\]
This compares two extremal values. The uniform realizing graph may
lose up to the displayed error at finite $n$.

For $r=2$ and $f$ equal to the fraction of present sides less
$\lambda$ times the empty-square indicator, the score in pair $i,j$
is $(p_i+p_j)/2-\lambda v_{ij}$. Thus every fixed vacancy price has
the same asymptotic extremal value under global averaging and under
the minimum over every pair of directions. A single uniformized graph
preserves all the pair pattern frequencies at once, so for
$|\lambda|\le M$ the price approximation is simultaneous with error
at most $(1+M)\varepsilon_{n,2}$.

In particular, a counterexample sequence of edge density
$p\to p_*>1/2$ can always be replaced by actual square-free graphs
with $p_i=p_*+o(1)$ uniformly in $i$, and
\[
 \min_{i\ne j}(v_{ij}-o_{ij})\ \ge (2p_*-1)^2-o(1).
\]
Indeed the signed corner inequality on all $n$ directions gives
$v-o\ge[n(2p-1)^2-1]/(n-1)$, and total variation controls the two
probabilities simultaneously. Every individual pair consequently
has a positive empty-square proportion bounded away from zero.

There is also a uniform degree restriction. Given any fixed
$0<\eta<1/2$, extend each input cube by pairs of coordinates. In each
new two-cube over an old vertex, add the perfect matching in the first
new direction at even old vertices and in the second at odd ones.
Use identical copies on the old directions. Each vertex gains one
edge in each two-coordinate extension. Mixed squares have just one
of their two new-direction sides. Hence square-freeness is preserved,
and the signed degree $2d-n$ remains unchanged under each extension.
Take $N\ge n/\eta$ minimal with $N\equiv n\pmod 2$. In the resulting
graph every degree divided by $N$ is within $\eta/2$ of $1/2$. The
mean density surplus is $(n/N)(p-1/2)$, with $n/N\to\eta$. Apply the
finite uniformization in dimension $N$. Its pointwise degree loss is
$o(N)$, so for all sufficiently large $N$ every degree lies between
$(1/2-\eta)N$ and $(1/2+\eta)N$. The positive mean surplus and the
uniform positive pair-vacancy conclusion persist, with limiting
surplus $\eta(p_*-1/2)$. This degree band is a bound on normalized
degrees.

## Simultaneous total variation on growing subcubes

A modification makes the total-variation error tend to zero even for
$r=\lfloor\log_2 n-6\log_2\log_2 n\rfloor$, while retaining an
$o(n)$ pointwise degree loss. Use a majority of an odd number $m$
of independent bottom-level gates, each a depth-$d$ recursive
majority of three. Partition the coordinates into
$k=\lfloor n/(m3^d)\rfloor$ disjoint address blocks of this form.
Each top output is fair, hence all $2^k$ cells still have equal size.
At a vertex at most $k(m+1)2^d/2$ incident edges cross between cells.

If a selected coordinate subcube touches $h$ bottom gates within a
single top block, the other $m-h$ votes are independent and fair
under a random root. The top output can vary only if the number of
positive votes among the untouched gates lies in an interval of $h$
consecutive integers. Its probability is at most
$h\binom{m-h}{\lfloor(m-h)/2\rfloor}2^{-(m-h)}$. Summing over top
blocks and using $\sum h\le r$ shows that the boundary fraction for
every $r$-tuple is $O(r/\sqrt{m-r+1})$ when $m\ge r$. The same
bounded-independent-cell estimate gives the square-root term of the
finite theorem, with this choice of $k$.

Take $m$ odd of order $(\log n)^3$ and $3^d$ of order $\log n$.
Then $k$ has order $n/(\log n)^4$, whereas $r 2^{r-1}$ is
$O(n/(\log n)^5)$. Thus $2^{r2^{r-1}}/2^k\to0$ and
$r\log n/2^k\to0$. The boundary probability tends to zero as
$O((\log n)^{-1/2})$. The relative maximum degree loss tends to
zero because $2^d/3^d\to0$. This gives one actual graph preserving
the full isometry-averaged input distribution, to $o(1)$ total
variation, in every ordered tuple of up to $r$ directions.

The independent small-cube replay is run with
`python3 -B projection_local_prices.py`. It exhausts the edge sets of
the two- and three-cubes for three signed price choices, checks
recursive-majority influences and sensitivities on all inputs of
sizes three and nine, verifies the labelled-isometry averaging
identity on all rooted three-cube subcubes, and checks a glued
six-cube against all 240 squares and all 64 degree inequalities.
