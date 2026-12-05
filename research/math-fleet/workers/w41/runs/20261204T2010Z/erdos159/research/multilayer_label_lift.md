# Simultaneously lifting independent sets through nested opposite sets

Let $G$ be a finite simple $C_4$-free graph, with triangles allowed. Take nested vertex sets $X_0\supseteq X_1\supseteq\cdots\supseteq X_k$, where $k\ge1$. At step $i=0,\ldots,k-1$ choose an edge $u_i v_i$ in $G[X_i]$ such that $X_{i+1}$ is **contained in** its genuine pentagon-opposite set in $G[X_i]$. Intermediate restriction to a high-minimum-degree induced subgraph is permitted. Let $a=\alpha(G[X_0])$.

Write $L_i=N_{X_i}(u_i)\setminus N_{X_i}[v_i]$ and $R_i=N_{X_i}(v_i)\setminus N_{X_i}[u_i]$. These exclusive sides are disjoint, and $X_{i+1}$ avoids them and both endpoints. Each $x\in X_{i+1}$ has a unique neighbor on either side. Existence comes from its pentagon, which has no chord since a chord would create a four-cycle. Uniqueness comes from the common-neighbor bound for $x$ and the appropriate endpoint. Write $\ell_i(x),r_i(x)$ for the two labels.

## The side graph and free labels

The union of all $2k$ sides induces maximum degree at most $D=2k-1$. Each side lies in an open neighborhood and so induces a matching and isolated vertices. An edge between $L_i$ and $R_i$ would close a four-cycle through $u_iv_i$. For $i<j$, each later side vertex has only one neighbor in each earlier side by label uniqueness. Each earlier side vertex also has at most one neighbor in each later side, by applying the common-neighbor bound to that outer vertex and the center of the later side. The sides are vertex disjoint across layers, since earlier sides avoid the entire next child.

Fix any independent $K\subseteq X_k$. Let $U(K)$ contain all side vertices with no neighbor in $K$. Its exact size is

$$
m(K)=\sum_{i=0}^{k-1}\bigl(|L_i|-|\ell_i(K)|+|R_i|-|r_i(K)|\bigr).
$$

Any independent subset of $U(K)$ can be joined to $K$. In particular every earlier label of either endpoint of a deeper edge lies in $U(K)$, independently of the choice of $K$. For a label $b$ at level $i<j$ of an endpoint $z\in\{u_j,v_j\}$, every $x\in X_k$ has a common neighbor with $z$ in the $j$th side, distinct from $b$. Thus $b$ cannot be adjacent to $x$.

Count these always-free labels. Each of the two endpoints of edge $j$ supplies two labels at each $i<j$, initially $4j$ entries. Labels of endpoints from different deeper edges cannot coincide. A coincidence would be on the same earlier level, whereas the two endpoints already have a common neighbor on the side of the earlier of their own two edges. For the endpoints of the same deeper edge, the only possible duplicate is one common neighbor, across *all* earlier levels combined. Hence

$$
m(K)\ \ge\ \sum_{j=1}^{k-1}(4j-1)=(2k-1)(k-1).
$$

With triangle exclusion, the two adjacent endpoints have no common neighbor. The lower bound then improves to $2k(k-1)$ and the side graph has maximum degree at most $2k-2$.

## Independence in the free side graph

For any finite $C_4$-free graph $Y$ on $m$ vertices of maximum degree at most $D\ge1$ and any integer $T\ge1$,

$$
\alpha(Y)\ \ge\ \frac{m}{2D}
\min\left\{\frac{D}{2^T+1},\frac{T}{6}\right\}. \tag{1}
$$

Choose a uniformly random independent set $I$. At a vertex $v$, condition on $I$ outside the closed neighborhood $N[v]$. This fixes an independent set of outside vertices. Among the $t$ neighbors of $v$ avoiding the fixed set, the graph consists of isolated vertices and disjoint edges. If $Z$ counts independent subsets of these $t$ neighbors then $1\le Z\le2^t$. The other extension is exactly $\{v\}$ inside $N[v]$. Conditional on omitting $v$, an isolated available neighbor is selected with probability $1/2$ and an endpoint of an available edge with probability $1/3$. Thus the conditional inclusion probability of $v$ is at least $1/(2^t+1)$ and the conditional expected number of occupied neighbors at least $(Z/(1+Z))(t/3)\ge t/6$. If $t\le T$ use the center contribution; if $t>T$ use the neighbor contribution. In both cases

$$
D\,\Pr(v\in I)+\sum_{w\sim v}\Pr(w\in I)
\ \ge\ \min\{D/(2^T+1),T/6\}
$$

after removing the conditioning. Summing over $v$ bounds the left side by $2D\,\mathbb E|I|$, proving (1).

Consequently every deep independent $K$ satisfies the simultaneous incidence inequality

$$
a-|K|\ \ge\ \frac{m(K)}{2(2k-1)}
\min\left\{\frac{2k-1}{2^T+1},\frac{T}{6}\right\}. \tag{2}
$$

For $k\ge3$, take $T=\lfloor\frac12\log_2(2k-1)\rfloor\ge1$. Since $2k-1\ge2^{2T}$, the minimum is $T/6$. Using a maximum $K$ in the last child gives

$$
\alpha(G[X_0])-\alpha(G[X_k])
\ge\frac{k-1}{12}\left\lfloor\tfrac12\log_2(2k-1)\right\rfloor. \tag{3}
$$

In particular a genuine depth-$k$ obstruction consumes $\Omega(k\log k)$ units of independence across its layers, even with triangles. Taking $K$ empty in (2) also bounds the sum of all side sizes by $12(2k-1)a/T$.

There is an exact weighted thinning form. Independently retain each $x\in K$ with probability $p_x$. For $c_D=(2D)^{-1}\min\{D/(2^T+1),T/6\}$ and the disjoint collection $\mathcal S$ of all side vertices, taking expectations in (2) gives

$$
a\ \ge\ \sum_{x\in K}p_x+
c_D\sum_{b\in\mathcal S}\ \prod_{x\in K\cap N(b)}(1-p_x).
$$

No independence is assumed between different free-label events. The always-free rows have empty products. Estimates (2) and (3) do not force a fixed power saving for unbounded depth.

The same counting applies to a witness after deletion of any edge $e$ internal to $X_k$. Such deletion leaves the free side graph unchanged. If $F$ is independent in $G[X_k]-e$, adjoining an independent subset of $U(F)$ yields an independent set in $G[X_0]-e$. Thus (2) holds with $\alpha(G[X_0]-e)$ on the left and $|F|$ in place of $|K|$. In particular the always-free labels apply even when $F$ contains both endpoints of $e$.

There is also a direct unrestricted consequence of (1). Every neighborhood of a $C_4$-free graph induces a matching and isolated vertices, so its maximum degree is at most $2a$. Taking $D=2a$ gives $|V|\le24a^2/\lfloor\frac12\log_2(2a)\rfloor$ for $a\ge2$. This yields a logarithmic improvement on the quadratic bound.

## A complementary single-edge bound

If $G$ is triangle-free, $N(z)\setminus\{w\}$ and $N(w)\setminus\{z\}$ together form an independent set for every edge $zw$. A crossing edge would create a four-cycle. For the $j$th edge this includes its $4j$ earlier endpoint labels and all its current side vertices. Omitting the current labels touched by $K$ yields

$$
a-|K|\ge 4j+|L_j|-|\ell_j(K)|+|R_j|-|r_j(K)|.
$$

At $j=k-1$ this gives a direct gain of $4(k-1)$. Taking $K$ empty gives the endpoint degree constraint $d_{X_j}(u_j)+d_{X_j}(v_j)+4j\le a+2$. With triangles allowed, the exclusive neighborhoods on each side induce matchings, with no crossing edges; a common neighbor of the endpoints has no edge to any other vertex in their combined open neighborhoods away from the endpoints. Thus the $4j$ earlier entries yield at least $2j$ independent vertices for $j\ge1$, including when the two endpoint lists have one common entry.

## Finite checks

Run `python -B multilayer_label_check.py` in this directory. The script uses the graph readers in `pentagon_depth_check.py` and `c4_only_pentagon_check.py`. It checks the conditional neighborhood counts exactly in 358,329 exterior configurations across all 8,598 labeled $C_4$-free graphs through six vertices. Across 3,943 chains it checks side degree bounds, endpoint-label multiplicities and 23,516 independent-set lifts, including restricted subchildren of polarity opposite sets and explicit constructions through six layers. One constructed edge has adjacent deeper endpoints sharing exactly one earlier label, as allowed in the reserve estimate. Counts are in `multilayer_label_results.json`.
