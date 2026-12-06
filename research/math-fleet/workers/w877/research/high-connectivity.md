# Packing-ratio reductions with prescribed or growing vertex connectivity

For every fixed integer $k\ge2$ one can require the target graph in the square-root minimum-degree reduction to have vertex connectivity at least $k$. A growing choice gives a different sufficient class for Erdős 159: graphs with vertex connectivity at least $\log_2\alpha$, minimum degree at least $c\sqrt\alpha/\log_2\alpha$, maximum degree at most $\varepsilon\alpha$, and any prescribed rational packing ratio $\alpha/b=r>2$. A fixed power saving on that class implies a fixed power saving on the original triangle-free graph order problem. The unrestricted saving remains open.

## Construction

Use the notation of the [square-root minimum-degree proof](sqrt-minimum-degree.md). It suffices to consider large $a$, with $2k\le\sqrt a$, and take $h=\lceil\sqrt a\rceil$. Keep the original low-degree peeling. Choose the prime $q$ between $Lk\sqrt a$ and $(2L+2)k\sqrt a$, increasing the constant $L=L(r,\varepsilon)$ as needed. Use the same $t$ copies of the core $G_0$ and the affine gadget $P$ and the same correction formula for $m$. Then $m\ge te q^2/2$ for $e=r-2$, and $rtq^2\le\alpha(H)=rt(b_0+q^2)\le C k^2a$. The backbone uses $h$ shifts and width $W\le128a$ as before.

The backbone has vertex connectivity at least $k$. Translation acts transitively within each part, and the map $U_i\mapsto V_{-i}$, $V_j\mapsto U_{-j}$ interchanges the parts and preserves every edge. The graph is connected and $h$-regular. The Watkins–Mader connectivity bound for a connected vertex-transitive graph is $2(h+1)/3$, which suffices. [Published statement of the bound](https://www.math.emory.edu/~rg/P70Y98.pdf)

The affine gadget itself remains connected after fewer than $k$ vertex deletions. In each position layer at least two entire abscissas have lost no outside vertices, since $h\ge2k$. On these abscissas, deleting fewer than $k$ core vertices removes fewer than $q$ edges from the underlying $K_{q,q}$. Such a deletion leaves it connected: each nontrivial cut of $K_{q,q}$ has at least $q$ edges. All surviving core vertices still belong to this subdivision, and every other surviving outside vertex keeps one of its $q$ neighbors. At least one of the $q^2$ matching edges between each successive pair of layers also survives.

In each copy of $G_0$, choose a maximal independent set, remove the chosen vertices, and repeat $k$ times on the remaining graph, using empty sets if exhausted. Each set has size at most $a$. A vertex chosen in none of them has a neighbor in each one, by maximality at the time of selection. Every selected vertex will have $k$ distinct backbone neighbors. Each copy of $P$ instead gets $k$ disjoint attachment edges at $k$ distinct outside vertices, which are independent.

Assign distinct attachment sites in $U$. For old vertices use $k^2$ intervals, one per pair (independent-set index, attachment index). Give the affine attachments one further interval. Each old interval needs at most $ta$ sites and the affine interval needs $tk\le ta$. Separate the intervals, including across cyclic wraparound, by at least $W$ unused indices. This fits, since $(k^2+1)(ta+W+1)=O_r(k^2 a)$ whereas the constant in $m\ge teL^2k^2a/2$ can be as large as necessary. Different intervals are at graph distance at least four in the backbone. A site is used by only one attachment edge.

After fewer than $k$ arbitrary vertex deletions, the remaining backbone is connected. Every surviving selected old vertex still has a backbone neighbor. Every surviving unselected old vertex still has one of its $k$ distinct selected neighbors. Each affine gadget stays connected and at least one of its $k$ disjoint attachment edges survives. This proves the required connectivity.

For a mixed cycle with one excursion into an attached piece, an excursion of length two uses two sites of the same selected vertex, which belong to different intervals. An excursion of length three uses adjacent selected vertices, which cannot belong to the same independent class, or adjacent affine attachments, which are impossible. In either realizable case the return path on the backbone has length at least four. A longer excursion has at least four edges, and the return path between distinct sites in $U$ has at least two. With two or more excursions the cycle uses a positive backbone segment between every pair of consecutive excursions: an attachment site has only one edge leaving the backbone. Each segment between sites in $U$ has length at least two. No new cycle has length at most five.

Packing and independence are consequently unchanged from the parameter formulas. An original selected vertex gains $k$ edges and every used backbone site gains just one. The resulting maximum degree is at most $\max(2a+k,q+1,h+2)$ and stays below $\varepsilon\alpha(H)$ for sufficiently large $L$. Minimum degree is at least $h\ge c\sqrt{\alpha(H)}/k$. For fixed $k$ this gives the square-root lower bound with a constant depending on $k$.

## Growing connectivity

Take $k=\lceil2\log_2(a+2)\rceil$. For all sufficiently large $a$ we have $2k\le\sqrt a$ and
$$\log_2\alpha(H)\le\log_2 a+2\log_2 k+O_{r,\varepsilon}(1)\le k.$$
Also $k=O(\log\alpha(H))$ since $\alpha(H)\ge rtq^2\ge a$. This gives the claimed lower bound on minimum degree. If the restricted class satisfies $|H|=O(\alpha(H)^{2-\eta})$ for some $0<\eta\le1/2$, then
$$n=O\bigl((a\log^2(2a))^{2-\eta}+a^{3/2}\bigr)=O(a^{2-\eta/2}).$$
A larger hypothesized saving may first be decreased to $1/2$. For the finitely many small $a$ excluded by these choices, $n\le a(2a+1)$ follows by greedy coloring from $\Delta(G)\le2a$.
