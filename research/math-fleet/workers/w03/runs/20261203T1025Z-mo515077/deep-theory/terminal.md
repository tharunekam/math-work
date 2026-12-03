# Terminal quotient spheres and the cycles remaining in a distance tail

Let $n>2$, let $Q=\mathrm{SL}_2(\mathbb Z/n)/\{I,-I\}$, and write $L_d$ for its distance-$d$ sphere, $h_d=|L_d|$, and $U_d=\bigcup_{j\ge d}L_j$. Give $U_d$ the induced subgraph from the undirected right Cayley graph with generators $s,t,t^{-1}$. It is a simple cubic graph before restriction. The native hexagons are the translates of the six-cycle arising from $(st)^3=1$. Their vertices are the six darts $g r^i,g r^i s$ for $i=0,1,2$ and $r=st$. Each $t$-edge belongs to one native hexagon, and every $s$-edge belongs to two distinct native hexagons. The three $t$-edges around a native hexagon cover its six vertices. These facts hold also at composite levels, since $r$ has order three, $s$ has order two, and $t$ has order $n$.

For a component $C$ of $U_d$, form a 2-dimensional cell complex $K(C)$ by attaching a disk to every native hexagon contained in $C$. Write $\tau(C)=\dim_{\mathbb F_2}H_1(K(C);\mathbb F_2)$. Equivalently, if $\beta(C)=|E(C)|-|V(C)|+1$ and $F$ is the number of complete native hexagons in $C$, then $\tau(C)=\beta(C)-F$. Indeed, one $t$-edge of each hexagon certifies linear independence of all these face boundaries.

## A terminal monotonicity criterion

**Theorem.** Suppose $n$ is even and $d\ge1$. If each component $C$ of $U_d$ satisfies $\tau(C)\le1$, then $h_{j+1}\le h_j$ for every $j\ge d$. If every component has $\tau(C)=0$, then $h_{d+1}<h_d$ whenever $U_d$ is nonempty.

In particular a strict increase at $d\ge1$ requires a single component having at least two independent cycles after filling the native hexagons. A sufficient condition for the strict conclusion is that every component have fewer vertices than the length of the shortest nontrivial projective congruence relation in the integral modular group.

**Corollary for the registered special linear group.** For even $n>2$, if $\tau(C)=0$ for every component of $U_d$, then $g_{j+1}\le g_j$ for every $j\ge\max(d,3)$. Indeed, components of all later tails also have rank zero by the homology injection below. Each nonempty quotient step therefore has $h_{j+1}-h_j\le-1$. In the even case the coefficient correction $c_j=g_j-2h_j$ has $c_{j+1}-c_j\le2$ for $j\ge3$, since its positive terms are two adjacent coefficients of size two or the antipodal coefficients $1,2,1$. Thus $2(h_{j+1}-h_j)+(c_{j+1}-c_j)\le0$. Beyond the last nonempty quotient layer, the original group has at most one further nonempty layer by $|{-T^k}|_G=1+|st^k|_Q$ and the exact central-lift formulas for all other elements. This observation is due to the independent reviewer.

### Counting degrees

Allow either parity of $n$ for the counting argument. For a component $C$ of $U_d$, let $b_i$ be its number of layer-$d$ vertices with $i$ neighbors in $C$. Only $i=0,1,2$ occur, because every layer-$d$ vertex has a predecessor in $L_{d-1}$. All vertices of $C$ above layer $d$ have degree three in $C$. Writing $\Delta_C=|L_{d+1}\cap C|-|L_d\cap C|$ and summing degrees gives

$$
 \Delta_C=2\beta(C)-2+b_0-b_2-|U_{d+2}\cap C|.
$$

The singleton component contributes $-1$ and otherwise $b_0=0$.

### Counting covered pairs

Let $A$ be the multigraph of complete native hexagons in $C$ in which each common $s$-edge gives an adjacency. Write $e_A=|E(A)|$, $k$ for its number of components, and $\beta_A=e_A-F+k$. An empty face set gives $e_A=k=\beta_A=0$. The union of these faces contains exactly $3F-e_A=2F+k-\beta_A$ disjoint $s$-pairs. Each separate face contributes three, and a shared pair has been counted twice. Any two faces meeting at a vertex contain the same $s$-edge there, and no $s$-edge lies on three faces.

We have $\beta_A\le\tau(C)$. For example, the union of the $F$ disks in $K(C)$ has $6F-2e_A$ vertices, $6F-e_A$ edges and $F$ disks. Its $k$ components have no second homology by uniqueness of $t$-edges, so the first homology has dimension $\beta_A$. All remaining cells of $K(C)$ are vertices and edges, and attaching them cannot kill a first homology class.

Each vertex in that union belongs to one or both of its native hexagons. If it lies in $L_d$, then it has at least two neighbors in $C$ from a face, so it is counted by $b_2$. If it lies above $d+1$, it is counted in $U_{d+2}\cap C$. Consequently a covered $s$-pair contributes at least one vertex to these two sets unless both endpoints are in $L_{d+1}$. Let $J$ be the number of covered $s$-pairs of that latter kind. Disjointness of the pairs implies

$$
 \Delta_C\le 2\tau(C)+\beta_A-k-2+b_0+J.
$$

When $n$ is even, the Cayley graph is bipartite by reduction mod two and permutation sign, so $J=0$. For a nonsingleton component with $F=0$ the bound is $2\tau(C)-2$. For one with $F>0$ use $k\ge1$ and $\beta_A\le\tau(C)$ to bound it by $3\tau(C)-3$. These bounds are nonpositive for $\tau(C)\le1$ and strictly negative for $\tau(C)=0$. Summing over the components yields the adjacent-sphere comparison.

### Why the conclusion persists

For nested induced subgraphs $C'\subseteq C$, the inclusion on the first homology of their filled complexes is injective. If a cycle in $C'$ is a sum of complete hexagon boundaries in $C$, then all three private $t$-edges of each disk in this sum must already belong to $C'$. These edges cover the six vertices. Inducedness now puts the full hexagon in $C'$, so the cycle already bounds there. Every component at a later level lies in one at the earlier level. Thus the hypothesis about the first homology holds throughout the remainder of the distance sequence.

### A component-size bound

Let $\sigma_n$ be the minimum word length of a nonidentity element of the integral projective modular group mapping to the identity in $Q$. If $|V(C)|<\sigma_n$, each fundamental cycle from a spanning tree of $C$ has length at most $|V(C)|$. Therefore every loop in $C$ lifts to a loop in the integral Cayley graph, giving a component isomorphic to $C$ in the inverse image. The lift is induced, since any missing edge between lifted vertices would project to an edge of $C$ and must lift to the same component.

The integral graph is a tree of native hexagons, glued along $s$-edges. Any cycle in a finite induced subgraph of that graph is a sum of complete native boundaries. For a simple cycle spanning both sides of a separating shared $s$-edge, the cycle contains both endpoints of that edge. If it has edges strictly on both sides, it omits the shared edge itself. The two arcs between the endpoints, each closed with the induced shared edge, are shorter cycles whose sum is the original cycle. Induction leaves individual hexagons. Hence $\tau(C)=0$. A numerical lower bound for $\sigma_n$ follows from the trace and parabolic argument in [the injectivity proof](layers.md).

## An obstacle at odd levels

For odd $n$ the same Euler estimate applies with $J$ retained. Large horizontal plateaus can affect the sign. Even within the integral tree of hexagons a finite set can have fewer outer boundary vertices than inner boundary vertices. Fix a vertex $y$ and its translation neighbors $yt,yt^{-1}$. Through each of these two neighbors take its native hexagon that excludes $y$. The two selected faces are at distance three in the dual tree. Their vertices are disjoint and there is no edge between them, because an edge between them would lie on a face at dual distance at most one from each. Their union has twelve vertices, each with one edge leading outside. Both edges to $y$ lead to the same outside vertex, so the outer boundary has at most eleven vertices.

A terminal layer consisting of precisely those two faces followed inward by precisely their outer boundary would increase at the final step. The example supplies an obstruction to a proof that arbitrary locally lifted tails have decreasing vertex boundaries at odd level. Actual distance spheres about one congruence-group identity need not realize this arrangement. For even $n$, a horizontal hexagon is impossible.

## Scope

The theorem yields a geometric obstruction to a late increase at even level and a descent criterion valid to the end once its hypothesis holds. Large intermediate components can contain many unfilled congruence cycles. No bound here determines the sign in that range or rules out odd-level plateaus. The correction transferring these quotient comparisons to the original special linear group is given in [the growth-polynomial identity](layers.md).
