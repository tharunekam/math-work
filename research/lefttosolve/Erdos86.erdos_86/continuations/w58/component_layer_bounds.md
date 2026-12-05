# Component imbalances in two-template cube extensions

For a spanning cube subgraph $F\subseteq Q_m$, define $I(F)$ as its isolated-vertex proportion and $B(F)=2^{-m}\sum_C|C_{\rm even}-C_{\rm odd}|$ over all connected components, counting isolated vertices as components. Define $D(F)=2^{1-m}|E(F)|-m/2$, the centered mean degree. For $m>0$, $p_F=|E(F)|/(m2^{m-1})$.

Take a square-free graph $H\subseteq Q_m$ with any proper two-coloring. Append $k\ge1$ coordinates. In every old-coordinate layer retain $H$. At each old vertex choose the same new-coordinate template $A\subseteq Q_k$ on color $+$ and $B\subseteq Q_k$ on color $-$, where $A,B$ are edge-disjoint and square-free. Let $P$ be the result and $U=A\cup B$. A mixed square with both old edges present uses opposite old colors; the two new edges cannot both be present. The two kinds of unmixed square are square-free in their own layers.

Let $b=B(H)$, $i=I(H)$, let $\alpha,\beta$ be the proportions of old vertices isolated with colors $+,-$, and let $\mu$ be the mean color with signs $+1,-1$. Then
$$
 B(P)=(b-i)B(U)+\alpha B(A)+\beta B(B),\qquad
 I(P)=\alpha I(A)+\beta I(B).
$$
Indeed, over each nonisolated connected component $C$ of $H$, the connected components are exactly $C\times L$ for the components $L$ of $U$. One can travel in $C$ at any fixed new vertex and traverse any $U$-edge at the old color supporting it, since $C$ contains both colors. Vertex parity on the product is the sum of the two parities, so its signed shore difference is the product of the two differences. Over an old isolate, only its assigned template is available. These facts prove both identities.

In any $k$-cube graph $T$, each component has at most $k$ times its smaller shore size in edges. Consequently $B(T)\le1-p_T$. Within each nonisolated component of $H$, the proper coloring is a choice of sign for cube parity, so $|\mu-(\alpha-\beta)|\le b-i$. The mean new-direction density $p'$ satisfies $2p'=p_U+\mu(p_A-p_B)$. Using $|p_A-p_B|\le p_U$ and $(\alpha-\beta)(p_A-p_B)\le \alpha p_A+\beta p_B$ yields
$$
  2p'-p_U\le(b-i)p_U+\alpha p_A+\beta p_B\le b-B(P).
$$
The last expression is nonnegative. Along any finite tower of such extensions, with block sizes $k_j$, template unions $U_j$ and component potentials $b_j$, this gives
$$
 D(H_r)-D(H_0)\le \tfrac12\sum_{j=1}^r k_j(b_{j-1}-b_j)
                    -\tfrac12\sum_{j=1}^r k_j(1-p_{U_j}).
$$
In particular, the first sum is at most $(\max_j k_j)(b_0-b_r)$. For unrelated finite towers from a fixed seed with largest block $o(\sum k_j)$, the limiting upper density is at most half. Along any *one fixed infinite tower* no block-size condition is required: $b_{j-1}-b_j\to0$ by summability, and its $k_j$-weighted average tends to zero by splitting off a fixed finite prefix. These assertions concern the two-template construction.

## Complementary templates and unrestricted block sizes

Now let $k\ge2$ and $A=K, B=\overline K$, where $K$ is square-free and every square has a retained edge. Both templates are then square-free. Here $B(U)=0$, and $B(P)\le i$. Two isolates of $K$ on one shore cannot have Hamming distance two: the square on the two differing coordinates would be empty. Their open neighborhoods are therefore pairwise disjoint. Each isolate has $k$ cube-neighbors in the other shore, giving at most $2^{k-1}/k$ isolates per shore. The same argument applies to $\overline K$, so $I(P)\le i/k$.

The exact degree increment is $D(P)-D(H)=\mu D(K)$, where $|\mu|\le b$. Moreover $4D(K)^2\le k$. To see it, square the sum of the edge signs $(+1) for present, (-1) for absent$ at each vertex and sum over vertices. The diagonal terms contribute $k2^k$; the cross terms of a square contribute $+8$ for an empty or full square and $-8$ for exactly two opposite retained edges, with all other contributions zero. Coverage and square-freeness therefore give $\mathbb E(2d-k)^2\le k$, and the asserted bound follows from the square of the mean.

In a complement tower, write $i_j=I(H_j)$. For $j\ge1$, $b_j\le i_{j-1}\le i_0/\prod_{a<j}k_a$, using block indices $a=1,2,\ldots$. Since all blocks have size at least two, $\sum_{j=0}^{r-1} b_j^2\le b_0^2+4i_0^2/3$. Cauchy–Schwarz gives the uniform finite estimate
$$
 \big|D(H_r)-D(H_0)\big|
 \le \frac12\sqrt{\Big(\sum_{j=1}^r k_j\Big)
                         \Big(b_0^2+\frac43i_0^2\Big)}.
$$
Thus even unrelated towers with macroscopic blocks cannot generate limiting density above half from a fixed seed under complement layers.

`component_layer_bounds.py` rebuilds the graphs, counts components directly, and verifies the identities and inequalities. It exhausts 6,320 proper-colored, square-free, edge-disjoint two-template steps from $Q_2$ by $Q_2$, including all 1,120 complement steps, and tests ten three-step towers. The occupancy and isolate checks cover every eligible $Q_2$ and $Q_3$ template. See `component_layer_bounds.json`.
