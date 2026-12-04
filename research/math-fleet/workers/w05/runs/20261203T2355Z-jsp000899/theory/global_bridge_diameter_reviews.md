# Independent review of three diameter arguments

The following reviews concern the stated exact manuscript versions.

## Extremal diameter degree

The [degree classification](../diameter_degree/sharp.md), SHA-256 00f11381e17e9829bcf171ab9e3bd2b6c960f5ee2f6af5d60efc52cb7e6ad992, passes. The saturated arc already has $d+1$ diametral neighbors and exhausts the $d$ chord lengths. Any additional site has $0<r<1$. With $c=(1-r^2)/2$ the claimed derivative bound follows from
\[
1-(c+r\cos u)^2-r^2\sin^2u
\ge c(2-c-2r)=c(1-r)(3-r)/2>0.
\]
The arccosine is thus on its smooth branch and the derivative has magnitude strictly below one. Consecutive arc vertices cannot map to distinct multiples of their angular step under this contraction. A site equidistant to the three or more noncollinear arc sites is their center. The argument includes $d=2$ and proves the sharp size $d+2$.

## A leaf on a regular odd diameter cycle

The [attachment proof](../diameter_induction/regular_cycle_attachment.md), SHA-256 cf6907e285d3b0749d52fe9c06cd17ac35569ef89e7bd866ad1a1576cafeff57, passes. A site off the cycle with two neighbors on it would create an even diameter cycle. Its unique farthest polygon vertex must lie exactly opposite the ray to the leaf, because a repeated spoke puts the leaf on a symmetry axis and the other axis orientation has two farthest vertices. The leaf radius is therefore $D-1$.

At the start of the interlacing calculation, the two old polygon vertices on the diameter-$D$ circle about $-1$ have arguments $\pm\delta/4$ relative to its center. The leaf has argument zero relative to that center. Its chord to either is strictly shorter than their mutual chord, proving $f_0<\delta$. The strict global contraction and the fixed final chord give the two-sided interlacing inequalities. For a pair of leaves, dividing the final trigonometric bracket by $2\sin(b/2)>0$ gives $r\sin(v-b/2)-\sin(b/2)$. The allowed interval for $v-b/2$ lies in $[3b/2,\pi-3b/2]$. Thus $\sin(v-b/2)\ge\sin(3b/2)$, and the stated $4\cos^2 b-1>1$ proves strict positivity even at $m=3$. The extra length is in an open gap between the old and first-leaf values.

## Chains on all diameter endpoints

The [endpoint chain and cover manuscript](../diameter_induction/endpoint_chains.md), SHA-256 7e13abc93a887cb6a6a61f21f8b4b82824b94a00b803e4daa7b0ec8950bc1b36, passes. Between two neighbors of an exposed endpoint $x$, any intervening vertex must join $x$ to meet both diameter edges in a convex polygon. Before its first forward neighbor $q_W$, choose a diametral neighbor $c$ of $q_{j+1}$. Its position is on the complementary hull arc beginning at $q_W$. The squared-distance difference to $q_j,q_{j+1}$ is nonpositive at $c$ and negative on the open arc from $c$ through $x$ towards $q_j$, since the bisector crosses the side at its midpoint and the complementary boundary only once. This proves the strict chains also for bipartite diameter graphs. The chain lengths give the displayed cap on possible leaf positions.

For the odd cycle, the two specified cycle chords give crossing arcs intersecting in exactly the stated leaf gap; they agree in the triangular case. After choosing the leaf parents, paths of order $t$ contribute $\lfloor t/2\rfloor$ to a minimum cover. A matching of the same size is constructed with one distinct leaf per parent and a maximum matching on each residual path. The sum $(n-m)+(\ell-p)+o=4$ in the extremal cover case gives precisely the two listed alternatives.
