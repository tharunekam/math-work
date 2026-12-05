# Lazy-walk mixing for rooted cube patterns and individual edge rows

Fix a restriction-closed class of square-free hypercube subgraphs, invariant under axis reorderings and translations, with graphs in arbitrarily high dimensions. The unrestricted class is permitted. A rooted pattern $F$ of order $r$ specifies a set of edges on the labeled $r$-cube, rooted at zero. For a graph $G\subseteq Q_n$ and a vertex $x$, let $h_F(x)$ be the probability that the cube rooted at $x$ with a uniformly sampled ordered injection of $r$ distinct directions has exactly the edge pattern $F$. Its global frequency is $\mathbb E_x h_F(x)$.

Let $L_n=(I+T_n)/2$, where $T_n$ flips one uniformly sampled axis. Equivalently, $L_n$ resamples a uniform coordinate with a fair bit. It multiplies the Walsh character of a set $A$ by $1-|A|/n$.

**Theorem.** There is a sequence of graphs approaching the maximum density, also achieving the upper signed-square endpoint if desired, with the following property. For every continuous real function $\phi$ of finitely many rooted pattern probabilities, put $u_n(x)=\phi(h_{F_1}(x),\ldots,h_{F_b}(x))$. Then for every $k_n=o(n)$ and every integer $t_n\to\infty$,
$$
 \sum_{1\le|A|\le k_n}|\widehat u_n(A)|^2\longrightarrow0,\qquad
 \|L_n^{t_n}(u_n-\mathbb E u_n)\|_2\longrightarrow0.
 \tag{1}
$$
Indeed (1) holds for every sequence whose full frequency profile converges to an extreme feasible profile. Ordinary density maximality alone suffices for a separate result below about individual edge indicators.

## The compact set of profiles

In dimension $j$, let $D_j$ be the finite allowed set of labeled graph patterns, and let $\Delta_j$ be its probability simplex. For $j\ge r$, the affine map $\pi_{j,r}$ takes the law of a labeled $j$-cube to the law of the $r$-cube at a uniform root with a uniform ordered direction injection. These maps compose. Consider the compact convex subset $K$ of $\prod_{j\ge1}\Delta_j$ consisting of invariant profile components $z_j$ with $\pi_{j,r}z_j=z_r$ for $j\ge r$. Invariance is under translations and label permutations. The profile of a finite graph through dimension $n$ is obtained by uniform root and axis sampling. Pad higher components arbitrarily by fixed points in their simplices. Every limit of finite profiles in diverging dimensions belongs to $K$, by finite consistency. This also shows $K$ is nonempty.

The first-coordinate edge probability is affine and continuous. Its maximum on $K$ equals the cofinal maximum density. Indeed maximizers in finite dimensions have cluster points in $K$, and conversely the invariant $n$-cube law $z_n$ for $z\in K$ is supported on actual graphs, so its expected edge density cannot exceed the finite maximum. One may successively maximize density and the signed-square statistic (an affine function of $z_2$). Choose an extreme point $z$ on the resulting face. This is extreme in $K$. For an elementary construction, successively maximize every pattern coordinate in a countable enumeration on the preceding face. Compactness yields a common point, coordinate separation makes it unique, and each maximization preserves the face property.

Here is the concentration fact used twice. Suppose random padded profiles of graphs in dimensions tending to infinity have coordinatewise expected values tending to an extreme $z\in K$. Then the random profiles converge in probability to $z$ in the compact product metric. Any subsequential distributional limit is supported on $K$ by finite consistency, and has barycenter $z$. If a probability measure with this barycenter were nontrivial, some pattern coordinate would be nonconstant. Splitting the measure at a threshold in that coordinate gives two distinct conditional barycenters in $K$ with convex combination $z$, a contradiction.

First draw an $n$-cube with law $z_n$. The expected frequencies through dimension $n$ agree with $z$, so there are deterministic realizing graphs in every sufficiently large dimension. Conversely, given any realizing sequence $G_n$ and any $m_n\to\infty$ with $m_n\le n$, take a uniform $m_n$-dimensional coordinate face. Its expected frequencies in each fixed dimension agree exactly with those of $G_n$, by uniform nested sampling. Its whole profile therefore converges in probability to $z$. In particular its frequency of each fixed pattern tends to $z_r(F)$ in $L^2$.

## From a face frequency to a vertex observable

Write $m=m_n$, sample a uniform free $m$-subset $S$ of the axes, let $J=[n]\setminus S$, and fix a root $x$. Let $h_{F,S}(x)$ be the occurrence probability when labels are injected into $S$. For $m\ge2r$,
$$
 \mathbb E_S(h_{F,S}(x)-h_F(x))^2\le r^2/m+r^2/n .
 \tag{2}
$$
The mean is $h_F(x)$. For its second moment sample two independent ordered injections conditional on $S$. Their intersection is nonempty with probability at most $r^2/m$, by a union bound over positions. Two independently sampled injections in all $n$ axes intersect with probability at most $r^2/n$. Conditional on disjointness both models give the same uniform ordered pair of disjoint injections, by permutation symmetry of the label sampling. The product of the two pattern indicators lies in $[0,1]$, which bounds the difference of their expectations by the two exceptional probabilities. This proves (2) uniformly in the root and in the graph.

Conditionally averaging $h_{F,S}(x)$ over the free root bits yields exactly the global $F$-frequency of that face. Thus face concentration and (2), by conditional Jensen, give
$$
 \left\|\mathbb E[h_F(x)-\mathbb E h_F\mid S,x_J]\right\|_2\longrightarrow0
 \quad\text{for every }m_n\to\infty.
$$
This squared norm is $\sum_{A\ne\varnothing}\Pr(S\cap A=\varnothing)|\widehat h_F(A)|^2$. Choose $m_n\to\infty$ with $m_nk_n/n\to0$. The weights on $|A|\le k_n$ tend uniformly to one. This proves the first part of (1) for one pattern.

A product of fixed pattern probabilities differs uniformly by $O(R^2/n)$ from a finite sum of order-$R$ pattern probabilities, where $R$ is the sum of their orders. Indeed independent injections for the factors have disjoint images except with this probability. Conditional on disjointness they are one uniform ordered injection with labeled blocks, and simultaneous occurrence tests only finitely many edges in the combined $R$-cube. Polynomial approximation on $[0,1]^b$ now gives the same low-level conclusion for any continuous $\phi$. The levels $|A|\ge k_n+1$ are damped by at most $(1-(k_n+1)/n)^{t_n}$. Taking $k_n=\lfloor n/\sqrt{t_n}\rfloor$ for large $n$ and using Parseval proves the walk statement. In particular, at these times the profile of a uniform root and that of its lazy-walk endpoint become independent in the sense of bounded continuous tests of finitely many profile coordinates.

## One marked edge at every density maximum

Let $P_r$ be the density maximum in dimension $r$, $f_i(x)\in\{0,1\}$ the individual direction-$i$ indicator in a finite graph, $p_i=\mathbb E f_i$, and $p=n^{-1}\sum_i p_i$. For $1\le r\le m\le n$,
$$
 \frac1n\sum_i(p_i-p)^2+
 \frac1n\sum_i\sum_{\varnothing\ne A\subseteq[n]\setminus\{i\}}
 \frac{\binom{n-1-|A|}{m-1}}{\binom{n-1}{m-1}}\widehat f_i(A)^2
 \le p(P_r-p)+(1-P_r)\frac{r-1}{m}.
 \tag{3}
$$
To prove this, take a uniform $m$-face and write $a_i$ for each of its $m$ directional densities. The average of any $r$ of its $a_i$ is at most $P_r$, by averaging densities over the corresponding $r$-subfaces. Thus at most $r-1$ entries exceed $P_r$. For a uniform axis $i$ of that face, $a_i(a_i-P_r)$ is at most zero below the threshold and at most $1-P_r$ above it. Its expected value is bounded by $(1-P_r)(r-1)/m$. As $\mathbb Ea_i=p$ this bounds $\mathbb E(a_i-p)^2$ by the right side of (3).

For the left side choose $i$ uniformly first, condition on $i\in S$, and sample the outside root bits. Now $a_i=\mathbb E[f_i\mid S,x_{[n]\setminus S}]$. Since $f_i$ ignores its own coordinate, the conditional projection retains the listed characters with exactly the binomial weights in (3). Parseval gives the equality with $\mathbb E(a_i-p)^2$.

Along every sequence with $p\to p_*=\lim P_n$, use $m_n\to\infty$ with $m_nk_n/n\to0$, and let $r_n\to\infty$ with $r_n/m_n\to0$. The right side of (3) vanishes. Just as in (1), this implies for every $k_n=o(n)$ and $t_n\to\infty$,
$$
 \frac1n\sum_i\left[(p_i-p)^2+\sum_{1\le|A|\le k_n}\widehat f_i(A)^2\right]\to0,\qquad
 \frac1n\sum_i\|L_n^{t_n}f_i-p\|_2^2\to0 .
$$

## Marked geometric squares and corner-averaged stars

At the upper signed endpoint, choose $r=2$. For distinct marked axes $i,j$, let $W_{\{i,j\}}(x)$ be $1$ if their geometric square through $x$ is empty, $-1$ if it has exactly two opposite edges, and $0$ otherwise. This observable is invariant under both marked flips. For **every** sequence realizing the pair $(p_*,s_+)$ and every $t_n\to\infty$,
$$
           \mathbb E_{\{i,j\}}\|L_n^{t_n}W_{\{i,j\}}-s_+\|_2^2\longrightarrow0 .
 \tag{4}
$$
The average is over uniformly sampled distinct axes. Full-profile extremality is unnecessary for (4).

Here is a proof including higher moments. Put $X_i=2f_i-1$. For any fixed $r$ and distinct marked axis set $I$ of size $r$, write
$$
 H_I(x)=2^{-r}\sum_{U\subseteq I}\prod_{i\in I}X_i(x\oplus\mathbf1_U).
$$
Then $H_I$ ignores the bits in $I$. When $r=2$ it equals $W_I$ by the signed four-corner identity. When $r>2$ suppose the full profile converges to an extreme $z$ on the upper signed endpoint, and let $c_r$ be its mean product of the $r$ incident edge signs in a random labeled $r$-cube. For $r=2$ simply put $c_2=s_+$.

Take random $m_n$-faces with $m_n\to\infty$ and $I\subseteq S$ uniformly inside the free axes. For $r=2$, their two signed/density statistics converge in probability to $(p_*,s_+)$. Indeed the analogous two-coordinate compact sets are nested under restriction, their averages are the ambient pair, and $(p_*,s_+)$ is extreme in their intersection. The same barycenter argument above applies. For $r>2$, full-profile concentration already proved gives both this convergence and convergence of the global $r$-star frequency to $c_r$.

On a fixed face $F$, the conditional mean $a_I=\mathbb E[H_I\mid S,x_{[n]\setminus S}]$ is the mean product of these marked incident signs at a uniform root of $F$. The upper-endpoint theorem in *anisotropic_signed_rigidity.md* shows that, whenever a deterministic sequence of such faces approaches $(p_*,s_+)$, its mean squared difference over $r$-tuples between $a_I$ and the face's $r$-star mean tends to zero. The version there first uses independent axis choices. Conditioning on distinctness changes bounded averages by $O_r(1/m_n)$. Thus the same conclusion holds in expectation for the random faces: a failure, by boundedness and concentration of $(p,s)$, would select a deterministic sequence of such faces approaching the endpoint with nonvanishing squared error. Combining with the stated mean convergence gives $\mathbb E(a_I-c_r)^2\to0$.

Now sample $I$ first. Conditional on $I\subseteq S$, the remaining $m_n-r$ free axes are uniform outside $I$. Since $H_I$ ignores all its marked bits, the last expression equals
$$
 \mathbb E_I\left[(\mathbb E_xH_I-c_r)^2+
   \sum_{\varnothing\ne A\subseteq[n]\setminus I}
   \frac{\binom{n-r-|A|}{m_n-r}}{\binom{n-r}{m_n-r}}\widehat H_I(A)^2\right].
$$
Choosing $m_n\to\infty$ with $m_n k_n/n\to0$ proves vanishing of all sublinear nonconstant Walsh levels in marked-axis average. The same lazy-walk argument as in (1) therefore gives $\mathbb E_I\|L_n^{t_n}H_I-c_r\|_2^2\to0$ and proves (4).

## A two-marked obstruction without corner averaging

Let the class consist of all parity-row graphs
$$
                     X_i(x)=\eta_i\chi_{[n]\setminus\{i\}}(x),\qquad \eta_i\in\{-1,1\}.
$$
This class is closed under taking coordinate faces, translations, and relabelings. On every transverse square the two parallel statuses in each of its directions differ, so the square has two adjacent retained edges. In every dimension $n\ge2$ these graphs have density $1/2$ and signed statistic zero.

There is a unique cofinal full profile in this class. For any fixed $r<n$, the Walsh masks $[n]\setminus\{i\}$ for $r$ distinct marked axes are independent over $\mathbf F_2$: any nonempty even subcollection sums to its own index set, and any odd subcollection sums to the complement of its index set, nonempty since $r<n$. Thus the selected incident signs at a uniform root are independent fair signs whatever the phases. Their values at all other vertices of the marked cube are determined by these signs and the transverse flips. The entire $r$-pattern law consequently depends only on $r$.

Nevertheless, for every pair $i\ne j$ the marked *root* product is $X_iX_j=\eta_i\eta_j\chi_{\{i,j\}}$. It has mean zero and $\|L_n^{t_n}(X_iX_j)\|_2=(1-2/n)^{t_n}$, tending to one if $t_n\to\infty$ but $t_n=o(n)$. Thus even uniqueness of the cofinal law and attainment of the upper signed endpoint within a restriction-closed class do not give (4) for this unsymmetrized two-marked test. Averaging over the four corners makes it zero, as (4) requires.

The rooted-pattern theorem averages axis labels before taking its test function. Formula (3) works for a single individually marked edge in axis average, and (4) for a marked signed square with its corner symmetry. The walk in these assertions resamples random coordinates. A single flip, or a nonlazy walk acting on high-frequency modes, need not have the same behavior. The normalized degree observable has its own nonlazy theorem in *extremal_degree_spectrum.md*.
