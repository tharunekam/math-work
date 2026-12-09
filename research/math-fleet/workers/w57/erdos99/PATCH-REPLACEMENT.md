# Refill tests and their boundary obstruction for Erdős 99

A gain in the interior can certify a smaller diameter if it pays for deleting the old diametral pairs. There is an exact matching test for that trade. On an explicit family of triangle-free, asymptotically dense configurations, even an unrestricted rearrangement of the deep interior cannot produce the gain. A better configuration exists for each member of the family, but it must place linearly many new points outside the deep interior.

## Exact finite replacement criterion

Let $A$ be an $n$-point 1-separated subset of the plane, $n\ge2$, with diameter $D$. Write $G$ for the graph on $A$ joining pairs at distance $D$. Fix a vertex cover $H$ of $G$ and a finite candidate set $Q$ disjoint from $A$. Suppose the candidates are mutually 1-separated and that every distance involving at least one candidate and another point of $A\cup Q$ is strictly less than $D$. For example, the latter property holds for $Q$ in the interior of $\operatorname{conv} A$. From an interior point one can continue a segment away from any other point of the hull, strictly increasing its length within the hull, whose diameter is $D$.

Form the bipartite graph on $A\setminus H$ and $Q$ with an edge at each distance strictly less than 1. A subset of these two vertex classes is 1-separated precisely when it is independent. Every such subset has diameter strictly smaller than $D$, as all old diametral edges have lost an endpoint. By Kőnig's matching theorem, the largest possible mixed packing from the two classes has size
$$
 n-|H|+|Q|-\nu,
$$
where $\nu$ is the maximum matching size. This formula permits discarding further old points and choosing a subset of the candidates. A mix of at least $n$ points exists exactly when $\nu\le |Q|-|H|$. An $n$-point subset can be rescaled to minimum distance exactly 1 if necessary. Consequently every global minimizer obeys $\nu\ge |Q|-|H|+1$ for every such $H,Q$.

Equivalently, let $X\subseteq Q$ be prescribed, and let $N(X)$ be the old points at distance less than 1 from some element of $X$. Keeping all of $X$ permits at most
$$
 |X|+n-|N(X)|-\tau(G[A\setminus N(X)])
$$
points from $X\cup A$, where $\tau$ denotes the minimum size of a vertex cover. The bound is attained by deleting $N(X)$ and then a minimum cover in the induced graph. This second formula records when an insertion pays two costs at once by conflicting with an endpoint of an old diameter pair. In contrast, the earlier contact-minimality capacity statement in the FP19 development also requires newly inserted free points to lie at distances strictly greater than 1. Here contacts within the replacements, including exact unit triangles, are allowed. [Published FP19 development, including its earlier deletion-capacity arguments](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/main/writeup/erdos99.md)

## An exposed-area bound for globally minimizing configurations

Let $H$ be any diameter cover, and let $S\subseteq A\setminus H$ be any additional old sites to remove. Let $U_{H,S}$ be the portion of the interior of $\operatorname{conv} A$ lying outside the open unit disks centered on $A\setminus(H\cup S)$. Every 1-separated subset of $U_{H,S}$ is compatible with the surviving centers, which among themselves have no original diameter edge. An insertion set of size at least $|H|+|S|$ would therefore contradict global minimality. This still holds when some insertion coincides with an old deleted center. Thus the packing number of $U_{H,S}$ is at most $|H|+|S|-1$.

Average the number of sites of a translated unit triangular lattice in the measurable set $U_{H,S}$ over one fundamental cell. The expectation equals $2|U_{H,S}|/\sqrt3$, so its ordinary planar area obeys
$$
 |U_{H,S}|\le \tfrac{\sqrt3}{2}(|H|+|S|-1).
$$
In particular the unfilled area for $S=\varnothing$ is controlled by the cost of deleting the diameter cover.

There is a limitation to uniform randomized deletion in this test. Set $X=A\setminus H$, put $K=\operatorname{conv} A$ and let $b(x)$ count the sites of $X$ at distance strictly less than 1 from $x$. If each site of $X$ is deleted independently with probability $p$, expected exposed area is $\int_{\operatorname{int}K}p^{b(x)}\,dx$ (with $p^0=1$). The right-hand side bound becomes $(\sqrt3/2)(|H|-1+p|X|)$. The integral is convex in $p$ because each exponent is a nonnegative integer, whereas the bound is affine. Hence the tests at $p=0$ and $p=1$ imply the entire uniformly averaged family. Taking an intermediate homogeneous deletion probability alone cannot reveal a violation missed at both endpoints. Spatially selected deletions retain more information.

## Triangle-free lattices that resist finite replacement

Classically, a packing is $k$-saturated if no $k-1$ members can be replaced by $k$ members. We use points of mutual distance at least 1, equivalently centers of radius-$1/2$ disks with disjoint interiors. Thue's packing theorem bounds the number density of any periodic such center packing by $2/\sqrt3$. [Fejes Tóth, Kuperberg and Kuperberg on saturation](https://arxiv.org/abs/math/9511225) · [Chang and Wang on Thue's theorem](https://arxiv.org/abs/1009.4322)

**Quantitative bound.** Fix an integer $m\ge1$, put $T=4m+2$, and choose $0<\eta\le 1/T^2$. Let $u=(1,0)$ and $v=(1/2-\eta,s)$, where $s=\sqrt{3/4+\eta-\eta^2}$. The lattice $L=\mathbb Z u+\mathbb Z v$ has no equilateral triangle with side 1. After deleting any $k\le m$ of its points, one cannot insert more than $k$ 1-separated points compatible with the remaining lattice.

The contact classification follows from the squared-length form $i^2+j^2+2(1/2-\eta)ij$. Its only unit differences are $\pm u,\pm v$, so the contact graph is bipartite. Each point of the plane lies at distance *strictly* less than 1 from some point of $L$. In its centered fundamental parallelogram the norm is bounded by the larger of $\|u+v\|/2$ and $\|u-v\|/2$, both strictly below 1.

Suppose a finite deletion set $S$ and insertion set $Q$ give a gain. We may cancel unchanged points and discard all but $|S|+1$ insertions. Every $q\in Q$ has an original lattice point at distance less than 1, and every such conflicting point lies in $S$. In the bipartite conflict graph on $S\sqcup Q$, some connected component $(S_0,Q_0)$ has $|Q_0|>|S_0|$. It contains at least one old point. Fix one as a root. A simple alternating path to another old point uses at most $|S_0|$ old vertices, and a path to a new point uses at most $2|S_0|-1$ edges. Thus every point of the component lies at distance less than $2m$ from the root. The patch $(L\setminus S_0)\cup Q_0$ is admissible: no point of $Q_0$ conflicts with an old point outside the component.

Repeat the patch at every vector of $TL$. Distinct patch roots have distance at least $T$, and their modified points have pairwise distance greater than $T-4m=2$ across different copies. No collision with any untouched lattice point is introduced. Each $TL$-period now contains at least $T^2+1$ centers, whereas its area is $T^2s$. But
$$
 \frac{s}{\sqrt3/2}-1
 =\frac{\eta-\eta^2}{(\sqrt3/2)(s+\sqrt3/2)}
 \le\frac{2\eta}{3}
 <\frac{1}{T^2}.
$$
The resulting number density exceeds $2/\sqrt3$, contradicting Thue. The argument covers deletions scattered across arbitrarily distant patches.

## Any improving finite competitor needs a boundary-layer gain

Use the configurations of [the odd-ring construction](LOCAL-MINIMA.md) with odd $K\ge201$. The old core $C$ consists of the sites of a translate of $L$ strictly inside the radius-$R-3$ disk, plus the designated boundary site $q$. The other points are the $K$ ring sites and two connectors. The diameter graph is the odd cycle of longest diagonals of the ring, since $\gcd(K,(K-1)/2)=1$. Both the ring contact component and every core site belong to the same connected triangle-free unit graph.

Set $m=10K^2$ and choose $0<\eta\le(4m+2)^{-2}$. The previous count gives $N=|A_K|\le(2\pi/\sqrt3)(R-2)^2+K+2<m$, using $R\le K/4$ from $\sin(\pi/K)\ge2/K$. Consider **any** 1-separated competitor $B$ with $|B|\ge N$ and diameter less than $D$. Write $S=A_K\setminus B$ and $Q=B\setminus A_K$. Let $Q_0$ be the new points in the open disk of radius $R-4$.

Every member of the infinite extending lattice omitted from $C$ lies at radius at least $R-3$, hence at distance strictly greater than 1 from $Q_0$. Every member of $C$ that remains in $B$ is also compatible with $Q_0$. Inserting $Q_0$ after deleting just $S\cap C$ therefore gives a packing of the entire extending lattice. The quantitative saturation result implies
$$
 |Q_0|\le |S\cap C|.
$$
On the other hand, $S$ must cover the odd diameter cycle, requiring at least $(K+1)/2$ ring vertices. Since $|Q|\ge|S|$,
$$
 |Q\setminus Q_0|\ge |S\setminus C|\ge (K+1)/2 .
$$
This conclusion holds for every alignment of the competitor. When the competitor stays in the old hull, those new points are in a width-4 outer annulus. The earlier construction supplies an actual competitor of diameter less than $D-1$. In particular, enlarging the number of movable interior sites, even up to the whole configuration, does not by itself overcome the boundary cost.

For a proof of Erdős 99 by replacement, one must produce a strict matching deficit in a true global optimizer under the assumption of triangle-freeness, or use another global argument. The present results explain why high leading density, triangle-freeness, extensive near-equilateral motifs and arbitrarily large deep-interior exchanges do not alone give that deficit.
