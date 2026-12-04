# Saturated leaf windows on an odd diameter cycle

Let the full diameter graph on its nonisolated vertices consist of one odd cycle of length $2h+1\ge5$ and pendant edges attached directly to its vertices. Let $p_0,\ldots,p_{2h}$ index the cycle vertices in hull order, and let $a_i$ count the leaves at parent $p_i$. For $d$ global positive distances,
\[
                      h+\sum_{j=0}^{h} a_{i+j}\le d
\]
for every cyclic starting index $i$. This uses $h+1$ consecutive parents. If equality holds and $h\ge3$, then every strictly interior parent $p_{i+1},\ldots,p_{i+h-1}$ in that window is leafless. At $h=2$, equality forces the circular gap occupied by the leaves of the middle parent to be divided into equal angular subarcs.

The standard structure for a diameter cycle gives the step-$h$ core edges. The single gap after $p_j$ on the endpoint hull contains precisely the leaves of $p_{j+h+1}$; see the [crossing and gap proof](../../diameter_induction/endpoint_chains.md). We use its monotone boundary-chain theorem: from any diameter endpoint, its successive endpoint distances strictly increase in either boundary direction through the first diameter neighbor. Indices of core vertices are modulo $2h+1$.

Take $A=p_i$, $B=p_{i+h}$, and their other cycle neighbors $U=p_{i+h+1}$, $V=p_{i+2h}$. The non-$B$ diameter neighbors of $A$ consist of its $a_i$ leaves and $U$, and the non-$A$ diameter neighbors of $B$ consist of its $a_{i+h}$ leaves and $V$. In the angular coordinate system of the [adjacent-parent lemma](adjacent_parents.md), $U,V$ are the final points of their lists. Indeed the leaves of $A$ are in the gap between $B,U$ and those of $B$ in the gap between $V,A$, on the unit minor arcs about their respective parents, so they precede the other core neighbor in angle from $AB$ or $BA$. The two lists are disjoint since a shared neighbor would be a second cycle. Consequently their squared cross-distance matrix gives a decreasing chain of $a_i+a_{i+h}+1$ positive lengths, from strictly below the diameter down to $|UV|$. Including the diameter gives $a_i+a_{i+h}+2$ lengths at or above $|UV|$.

The forward boundary interval from $U$ to $V$ goes through $h-1$ core gaps, each filled by the leaves of one of the parents $p_{i+1},\ldots,p_{i+h-1}$. Its number of boundary steps is
\[
                       \ell=h-1+\sum_{j=1}^{h-1}a_{i+j}.
\]
No diameter has both endpoints in this interval: among cycle vertices its core-index width is $h-1$, smaller than a diameter step, and every leaf there has its parent strictly outside the interval. Hence the monotone endpoint-chain theorem gives $\ell$ distinct positive lengths from $U$ along this interval, ending at $|UV|$. Joining the two chains and counting $|UV|$ once proves the claimed inequality.

On equality the rank of $|UV|$ among all positive lengths is exactly $\ell$. Within this interval every one-step extension of a nonempty subinterval strictly increases its chord length by the monotone endpoint-chain theorem and absence of internal diameters; the same holds from zero step to one. A chord at step $t$ has rank at least $t$ along a nested chain from step zero, and at most $t$ by extending inside the interval to the rank-$\ell$ chord at step $\ell$. Thus *each* subchord has rank precisely its step count. If $\ell\ge2$, all successive sides in the interval have the first global length and all successive two-step chords the second. Its vertices lie on one circle, equally spaced in order. For $\ell=2$ this follows from the circumcircle of the isosceles triangle; in general the two fixed lengths and strict convexity make every exterior turning angle the same by the cosine law, yielding a single planar rotation advancing the path.

If $h\ge3$ there are at least three core sites on the interval. A leaf in any of its gaps, together with that gap's two core endpoints, already determines the diameter-radius circle centered at its parent. Hence its parent is diametrally connected to *all* the at least three core sites of the interval, contradicting the assumed cycle with pendant edges only. For $h=2$ the interval is a single gap lying on the unit circle about its middle parent (after diameter normalization). The equal successive chord lengths give equal angular subdivisions of its minor arc, including the one-subarc case with no leaves.

This theorem does not assume that every bounded leaf window is saturated, or that a sparse cycle must be regular.
