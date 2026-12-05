# Dyadic return times of the signed corridor graph

Fix a corridor width and let $D$ be the finite directed graph of retained pairs of histories together with their parity bit. Use $J(u,v,c)=(v,u,1-c)$. This is a fixed-point-free involutive graph automorphism. A candidate incoming clock $p=2^e$ is admissible precisely when some $x$ admits a directed path of length $p$ to $Jx$. This is a test of the local interface; it imposes no finite-seed boundary condition.

If such a path exists, applying $J$ gives a path back of the same length. Therefore $x,Jx$ lie in a common strongly connected component $C$. Let $h$ be the greatest common divisor of the lengths of its nonempty closed walks. Then $h$ divides $2^{e+1}$. A component with nontrivial odd part cannot contribute.

**Cyclic classes.** In $C$ fix a base vertex and assign each vertex $v$ its distance along a chosen directed tree from the base, modulo $h$. Along an edge this coordinate increases by one. To verify this directly, append any return path to the base to the two paths obtained with and without that edge; the resulting closed walk lengths differ by the tree defect. Conversely, closed walk lengths are sums of the edge defects, so the gcd of the defects is exactly $h$. The automorphism $J$ acts by a translation Δ on these classes, since it preserves edges and $C$ is strongly connected. Its square is the identity, so $2Δ=0$ mod $h$.

* If $h=2^r$ and Δ is nonzero, Δ equals $h/2$. The congruence $2^e=Δ$ mod $h$ has the single solution $e=r-1$. A directed distance computation from $x$ through depth $h/2$ tests this solution exactly. A shorter path to $Jx$ is impossible by the same congruence.
* If $h$ is a power of two and Δ is zero, every sufficiently large dyadic clock is admitted at each vertex of the component. The closed-walk lengths at $x$ have gcd $h$: transport any closed walk at another vertex along a fixed pair of paths and subtract the length of the path out and back. Finitely many closed-walk lengths already generate that gcd. After division by $h$, their nonnegative sums include every sufficiently large integer (reduce modulo one generator, then append its multiples). Append such loops to a fixed $x$-to-$Jx$ path, whose length is divisible by $h$.
* An isolated component without a positive-length closed walk cannot contribute. The implementation uses a zero gcd for this case.

Consequently, detecting a cofinite dyadic spectrum requires no unbounded matrix squaring. Every isolated attainable exponent in a finite spectrum is read from the period of a component. If an exceptional component has period $h$, its first $h$ cyclic classes each contain a vertex. Thus each isolated clock has $2p\le |C|$. A general distant-gap obstruction still requires ruling out period-a-power-of-two components with zero translation at other widths or for the physically anchored starts. Neither is assumed here.

The executable reuses the independently audited scalar-history and two-sided word filters, then computes ordinary directed components and their gcd periods on the signed graph. The prior program instead stopped when successive powers of the Boolean adjacency relation repeated. Both characterize paths of exact dyadic length. The table compares their outcomes at every width from 5 through 63; it certifies these finite computations only.


The only nonempty signed graphs are at distances 5, 21, 23, and 56. The accepted pairs (distance, incoming clock) are (5,1) and (21,2). All other distances in the stated range have no dyadic clock.
