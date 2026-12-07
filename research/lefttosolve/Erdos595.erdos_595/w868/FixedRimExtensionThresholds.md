# The exact size of a failed prescribed extension on a cone

This is a statement about extending prescribed **rim edges** to a triangle-safe natural-number colouring of one cone. The cone itself always has a two-colour triangle-free cover. The result does not impose the prescription on an arbitrary colouring.

Let $U$ be triangle-free with uncountable vertex chromatic number, and put
\[
 \theta(U)=\min\{|X|:X\subseteq V(U),\,\chi(U[X])>\aleph_0\}.
\]
There is a triangle-free rim $H$ projecting homomorphically to $U$, and one edge labelling $c:E(H)\to\mathbb N$, with these two properties:

1. For every $D\subseteq E(H)$ of size less than $\theta(U)$, **every** map $D\to\mathbb N$ extends to a triangle-safe total colouring of the cone over $H$.
2. Some restriction of the **one fixed** $c$ to exactly $\theta(U)$ edges has no such extension.

In particular, the minimum cardinal of a bad restriction of the fixed prescription is exactly $\theta(U)$; no assumption about the chromatic number exceeding a space of whole row assignments is used.

**Small prescriptions.** Take the projections of both endpoints of the edges of $D$. For infinite $D$ this gives at most $|D|$ vertices; finite $D$ gives finitely many vertices. By definition this induced base subgraph has a proper countable vertex colouring. Pull it back to the incident rim vertices as colours on their spokes, extending arbitrarily to all other spokes. On each prescribed rim edge the endpoint spokes now differ, regardless of the given edge label. For each unprescribed rim edge choose a label different from the common spoke colour if the two spokes agree. Since the rim is triangle-free, this colours the entire cone. This argument does not apply to arbitrary prescriptions that already fix spokes.

**A sharp bad restriction for every $\theta(U)$.** Let the rim be the independent blow-up on $V(U)\times\omega_1$, with two vertices adjacent exactly when their base points are adjacent. Use J. T. Moore's [*A solution to the L space problem*, Theorem 1.1](https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf) as in the [fixed rim theorem](https://github.com/tharunekam/math-work/blob/2e87cf7a46dc70ad126921b4707c949ee7858119/research/lefttosolve/Erdos595.erdos_595/w868/FixedLabelUnrestrictedRim.md). Its rectangular colouring on pairs of $\omega_1$, composed with a surjection onto $\mathbb N$, attains every natural colour on every pair of uncountable sets (in the ordered orientation); assign a harmless default to equal ordinal coordinates. This colours the entire rim in advance.

Pick $X$ achieving $\theta(U)$, restrict to all rim edges over $X$, and suppose the spokes were assigned. On each fibre, one spoke colour $n(u)$ occurs uncountably often. Two adjacent $u,v\in X$ have the same selected colour, since $\chi(U[X])>\aleph_0$. The rectangular property gives an actual edge of that very label joining witnesses in their respective fibres. This is a forbidden cone triangle. There are at most $\theta(U)$ restricted rim edges, since $\theta(U)\ge\aleph_1$ and the fibre size is $\aleph_1$. By the preceding lower bound there are exactly $\theta(U)$.

**Elementary replacement when $\theta(U)\ge 2^{\aleph_0}$.** Use $V(U)\times 2^\omega$, joining $(u,x)$ to $(v,y)$ exactly when $uv$ is an edge and $x\ne y$. Label this edge by the first difference of $x,y$. For any spoke assignment on the fibre $u$ there is a finite binary word $s(u)$ such that both immediate child cylinders contain a point of spoke colour $|s(u)|$: otherwise start at the empty word and recursively choose a child missing the current length as a colour; the resulting branch would have no natural colour. There are only countably many finite words. Two adjacent base vertices in $X$ have the same selected word; witnesses from opposite children again give a forbidden triangle. The edge set over $X$ has size at most $\theta(U)\cdot2^{\aleph_0}=\theta(U)$. This proves the same exact threshold here by elementary ZFC; see [the complete Cantor rim construction](https://github.com/tharunekam/math-work/blob/2e87cf7a46dc70ad126921b4707c949ee7858119/research/lefttosolve/Erdos595.erdos_595/w868/ContinuumFixedRim.md).

## An elementary hierarchy without a fixed finite-beth bound

For every integer $n\ge1$, set $\kappa=(\beth_n(\aleph_0))^+$. On the increasing $(n+1)$-tuples from $\kappa$, join two consecutive sliding windows of an increasing $(n+2)$-tuple, in either order. Write $\mathrm{Sh}_m$ for the length-$m$ version; $\mathrm{Sh}_1$ is complete. These are the classical shift graphs of Erdős and Hajnal; see [Avart, Łuczak and Rödl, *On generalized shift graphs*, Fund. Math. 226 (2014), 173–199](https://doi.org/10.4064/fm226-2-6). Every $\mathrm{Sh}_m$ for $m\ge2$ is triangle-free: a least-first-coordinate vertex in a triangle would have both other vertices as outgoing successors with the same first coordinate; they cannot be adjacent.

A proper $\lambda$-colouring of $\mathrm{Sh}_{m+1}$ induces a proper $2^\lambda$-colouring of $\mathrm{Sh}_m$ by giving each tuple the set of colours of its outgoing one-coordinate extensions. For adjacent $s,t$ in the forward order the colour of their common longer tuple belongs to the set for $s$ and is absent from that for $t$, by adjacency to each outgoing extension of $t$. Thus a proper countable colouring of $\mathrm{Sh}_{n+1}(\kappa)$ would assign $\beth_n(\aleph_0)$ colours to the complete graph on $\kappa$, impossible.

Conversely, if $\mathrm{Sh}_m$ has a proper colouring by binary words indexed by an infinite cardinal $\lambda$, colour each forward edge $s\to t$ by the first bit where its endpoint colours differ and the bit on $s$ at that position. There are $\lambda$ colours. Two consecutive edges with identical labels would demand opposite values of the designated bit at their common tuple. Since the forward edges of $\mathrm{Sh}_m$ are the vertices of $\mathrm{Sh}_{m+1}$, this gives a proper $\lambda$-colouring there. Any subgraph of $\mathrm{Sh}_{n+1}(\kappa)$ on at most $\beth_n(\aleph_0)$ vertices uses at most that many underlying ordinals. Give those coordinates distinct initial colours; iterating the converse construction produces a proper countable colouring. Hence
\[
 \theta\bigl(\mathrm{Sh}_{n+1}(\kappa)\bigr)=\kappa .
\]

Applying the elementary Cantor-fibre transfer gives a two-layer-coverable $K_4$-free cone of size exactly $\kappa$, with a fixed nonextendible prescription on $\kappa$ rim edges, although **every** prescription on at most $\beth_n(\aleph_0)$ rim edges extends on this same entire cone. Therefore a failed one-vertex extension of an arbitrary rim precolouring cannot in general be detected below any fixed finite-beth cutoff. This places no such bound on specially selected, extendible precolourings made by an online strategy.
