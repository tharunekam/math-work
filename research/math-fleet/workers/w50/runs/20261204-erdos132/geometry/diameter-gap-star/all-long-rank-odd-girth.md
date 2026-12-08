# Pinned long distances at a diameter boundary and odd cycles of every long-rank union

Suppose a planar set of $n$ sites has distances $r_1=D>r_2=1>r_3>\cdots$. An index means a rank among distinct distances, not multiplicity. If ranks two and three each occur more than $n$ times, every odd cycle of length $g$ in the union of the first $K$ ranks, $K\ge3$, satisfies

$$n+11\le [182+28(K-2)(9K-11)]g.$$

For $K=2$ the [sharper bound](mixed-odd-cycle-linear-length.md) is $n+11\le168g$. If $r_{K-1}\ge D/\sqrt2$, the factor 28 in the displayed bound improves to 7. No assumption about $r_{K-1}$ is needed for the factor 28. The statement is finite and allows any available rank $K$.

## A pin at any prescribed site

Let $B$ be a set of sites of diameter $L$. Fix a site $p$, possibly outside $B$, a radius $0<r<L$, and a quadrant of the circle of radius $r$ about $p$. Let $S$ consist of sites of $B$ in that quadrant having some $L$-mate in $B$. Suppose any distance from $B$ to $B$ above $r$ has at most $a$ possible values. Then $|S|\le 2a$.

The assertion holds for up to two sites since $a\ge1$. Otherwise choose a site $x$ strictly between the first and last angular directions of $S$ in the quadrant. Take its $L$-mate $y$. This mate is different from $p$, since $|x-p|=r<L$. Distances to $y$ are maximal at $x$ among the sample. On a positive-radius circle centered at $p$, the squared distance to $y\ne p$ is a constant minus a positive multiple of the cosine of the angle from $py$. Its only angular maximum is opposite $py$. If that direction lay outside the arc between the two extremes, an angular interior sample would be strictly below the greater of the two endpoint values: on the arc the cosine distance profile would be strictly monotone or have only a minimum. Thus the direction opposite $py$ belongs to the closed arc between the extremes.

Every sample lies within $\pi/2$ of that opposite direction. Therefore for every $z\in S$,
$$|z-y|^2=r^2+|y-p|^2-2(z-p)\cdot(y-p)>r^2.$$
There are at most $a$ possible values. A circle about $y$ meets the chosen circle about the distinct center $p$ at most twice. This proves the bound. Partition the full circle into four disjoint angular quadrants (assign shared boundary rays to one side) to get at most $8a$ such sites. If the maximum pair distance in $S$ is at most $\sqrt2\,r$, its direction vectors have pairwise nonnegative scalar products. For a set with at least three distinct directions they then fit in one closed right angle, giving the stronger $2a$ bound for the full circle. For at most two it holds directly.

Apply this to all diameter endpoints of $A$ with $r=r_i$, $i\ge2$, to get at most $8(i-1)$ such endpoints per center. Apply it also to the ordinary sites, meaning all sites outside the original diameter endpoints $E$. Their pairwise distances are at most one, and a site with an ordinary unit mate is an endpoint of their unit diameter. For $i\ge3$ the bound on such endpoints in the $r_i$-circle about any center is $8(i-2)$: the distance $D$ is absent on the ordinary subset. If the relevant subset has no diameter-one pair, this latter assertion is empty.

## Turning an odd cycle into two covers

Let $V$ be the vertices of the given odd cycle, with $s$ original diameter endpoints and $t$ ordinary sites ($g=s+t$). For either a diameter edge or an ordinary unit edge $xy$ disjoint from $V$, at least one of its endpoints lies at distance larger than $r_K$ from some vertex of $V$. Indeed otherwise the cycle would fit in the two disks of radius $r_K$ about $x,y$. Their centers are farther apart than $r_K$, so each closed half of the common lens has diameter strictly below $r_K$, by scaling the [strict half-lens argument](mixed-odd-cycle-linear-length.md). Every cycle edge would strictly cross the line $xy$, contradicting oddness.

Construct a cover of the diameter graph. Include the $s$ cycle diameter endpoints and at most two nonpendant diameter neighbors of each; the two-neighbor bound is in the preceding mixed-cycle note. For each of the $g$ cycle vertices include all diameter endpoints on its $r_i$-circles for $2\le i\le K-1$. An edge not already meeting the cycle has a close-rank attachment just proved. In the attachment of rank one its endpoint has a second diameter edge, hence is nonpendant. All other attachments are expressly in the selected circles. Thus the diameter graph has a vertex cover of size

$$k\le 3s+4(K-1)(K-2)g.$$

Construct a cover of the ordinary unit graph. Include the cycle's ordinary vertices that have ordinary unit mates; there are at most $t$. For every cycle vertex $p$ select at most the two angular extremes of its ordinary unit neighbors. These neighbors lie on a short arc of the unit circle about $p$, and each strictly intermediate one has no ordinary unit mate other than $p$. This follows by the same strict angular argument for an equal-radius disk: with $y\ne p$, the part of the unit circle within one of $y$ subtends an interval strictly shorter than $\pi$, and every strict intermediate lies in its interior. Hence the two extremes cover any ordinary edge disjoint from $V$ whose endpoint is a unit neighbor of a cycle vertex. Omit any selected site having no ordinary unit mate. Finally include all the ordinary unit-active sites on the cycle vertices' $r_i$-circles for $3\le i\le K-1$. The strict half-lens property supplies every needed attachment. The resulting ordinary unit cover has size

$$q\le t+2g+4(K-2)(K-3)g.$$

If $r_{K-1}\ge D/\sqrt2$, all circles used in the two rank sums satisfy the single-quadrant criterion. Both factors 4 in these two displays become 1.

## Counting

The [third-distance linear cover argument](third-distance-linear-cover.md) gives $n+11\le56k+7q$. Insert the two bounds and use $168s+7t\le168g$. This gives the stated constants. For example the first-three-rank union has odd girth at least $(n+11)/630$ without any gap assumption, and at least $(n+11)/294$ under $r_2\ge D/\sqrt2$. A geometric failure in the ordinary Erdős problem satisfies the richness assumptions on both ranks.

The pin argument and the global cycle implication are paper deductions. They do not by themselves give an unrestricted solution.
