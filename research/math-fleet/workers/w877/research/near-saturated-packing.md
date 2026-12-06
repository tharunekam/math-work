# An order bound for a nearly saturated anticomplete pentagon packing

Let $G$ be a finite simple graph without a four-cycle. Write $a=\alpha(G)$ and suppose $G$ contains $b$ pairwise vertex-disjoint pentagons with no edges between different pentagons. The family need not be maximum. Two nonadjacent vertices from each pentagon form an independent set of size $2b$, so $D=a-2b\ge0$.

Then

$$
|V(G)|\le 10b+\max\{64D^2,\;60b^{2/3}D^{4/3}\}.
$$

If $D=0$, the graph is exactly the disjoint union of the $b$ pentagons. More generally, for fixed $K>0$ and $0<\eta\le1$, the existence of such a packing with $D\le K a^{1-\eta}$ implies $|V(G)|=O_K(a+a^{2-4\eta/3})$. The proof allows triangles elsewhere in $G$.

## Exceptional vertices

A vertex outside a packed pentagon cannot see two nonadjacent vertices of that pentagon. Those vertices already have a common neighbor on the cycle. A second common neighbor would give a four-cycle. Thus an outside vertex has at most two neighbors on any individual pentagon, and two neighbors must be consecutive. Each edge of the pentagon has at most one common neighbor outside it, again by four-cycle exclusion. At most $5b$ outside vertices see two vertices of at least one packed pentagon. Call these vertices exceptional.

Every vertex outside the packing, exceptional or otherwise, can be added to a suitable independent set containing two vertices per cycle. Its neighbors remove at most two vertices from each pentagon. The three or more remaining vertices contain an independent pair because a pentagon has no triangle. Four-cycle exclusion rules out chords, and there are no edges between packed cycles. Hence an outside vertex forces $a\ge2b+1$. This proves the assertion when $D=0$.

## Independent selections from the remaining vertices

Let $X$ be the set of nonexceptional outside vertices, and put $N=|X|$. Form a family of forbidden triples in $X$. A triple is forbidden if its three vertices have neighbors at three distinct positions of one packed pentagon. Each vertex of $X$ has at most one neighbor on each pentagon.

Any independent set $Y\subseteq X$ avoiding all forbidden triples meets at most two positions of each pentagon through its neighbors. Otherwise the vertices witnessing three distinct positions would be distinct and would form a forbidden triple. Two vertices per pentagon may therefore be appended to $Y$, exactly as above. Consequently $|Y|\le D$.

## Bounding the load at one packed vertex

Assume first that $b,D>0$. Fix a vertex $v$ of $G$ and write $W=N_G(v)\cap X$. The graph on $W$ has maximum degree at most one: a two-edge path in the neighborhood of $v$ would create a four-cycle. Choose an independent subset $U$ of $W$ of size at least $|W|/2$. Select each member of $U$ independently with probability $\rho\in(0,1]$.

Consider any packed cycle not containing $v$. For any one of its five positions $z$, there is at most one member of $U$ adjacent to $z$, since such a member is a common neighbor of $z$ and $v$. A vertex of $U\subseteq X$ hits at most one position of that cycle. Three specified positions can therefore all be hit only by three distinct sampled vertices, an event of probability at most $\rho^3$. With probability at least $1-10\rho^3$ the sample hits at most two positions, leaving an independent pair. If $v$ belongs to a packed cycle, sampled vertices hit only $v$ on that cycle and an independent pair always survives. These pairs can be chosen simultaneously because the packed cycles are anticomplete.

By adding two vertices per successful cycle to the sample and taking expectations, we get
$$
D\ge \rho |W|/2-20b\rho^3 .
$$
Set $\rho=\min\{1,(D/(20b))^{1/3}\}$. In both cases, the number of neighbors lying in $X$, for *any* ambient vertex $v$, is bounded by
$$
|N_G(v)\cap X|\le L:=4\max\{D,(20b)^{1/3}D^{2/3}\}.
$$
This bound in particular applies to each of the five positions of a packed pentagon. The number of distinct forbidden triples is consequently at most $T=10bL^3$. For $b=0$ there are no forbidden triples and we take $T=0$.

For $N\ge1$ the number of edges of $G[X]$ is at most $N^{3/2}$. Indeed, every pair has at most one common neighbor, so the mean degree is at most $(1+\sqrt{4N-3})/2\le\sqrt N+1/2$. Multiplying by $N/2$ gives the stated edge bound.

## Sampling and deletion

If $N=0$ the order is at most $10b$. Otherwise sample each vertex of $X$ independently with probability

$$
p=\min\bigl\{1/(4\sqrt N),\,\sqrt{N/(4T)}\bigr\},
$$

omitting the second entry if $T=0$. From the sampled set delete one vertex of each surviving edge or forbidden triple that has not already been destroyed. The result is independent and avoids every forbidden triple. Its expected size is at least

$$
pN-p^2N^{3/2}-p^3T\ \ge\ pN/2.
$$

The first loss is at most $pN/4$ by the first restriction on $p$, and the second is at most $pN/4$ by the second restriction. Some resulting set attains at least the expectation, while every resulting set has size at most $D$. Therefore either $\sqrt N/8\le D$ or, when $T>0$, $N^{3/2}/(4\sqrt T)\le D$. In the first case $N\le64D^2$. In the second,
$$
N\le (16TD^2)^{1/3}=(160bD^2)^{1/3}L.
$$
If $D\ge20b$ this is at most $8D^2$. If $D\le20b$ it is at most $4(3200)^{1/3}b^{2/3}D^{4/3}<60b^{2/3}D^{4/3}$. Add the $5b$ packed vertices and at most $5b$ exceptions. This gives the claimed estimate. The linear term $10b$ matters when $\eta>3/4$: disjoint pentagons have $D=0$ and order $5a/2$.

## Consequence for Erdős 159

Choose $b$ maximum. The separate small-packing estimate bounds the order by $400b^2+4a(\lfloor\sqrt{2a-1}\rfloor+2)$. Combining the two estimates, any family with $a\to\infty$ and $|V(G)|=a^{2-o(1)}$ must satisfy both $b=a^{1-o(1)}$ and $a-2b=a^{1-o(1)}$. The estimates leave open, for example, the regime $b$ proportional to $a$ with coefficient strictly between zero and one half. [Small-packing estimate](anticomplete-packing.md)
