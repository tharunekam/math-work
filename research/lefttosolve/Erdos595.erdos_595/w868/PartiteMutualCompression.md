# The sharp chromatic threshold for the size of a mutual-ultrafilter base

Let B be a simple graph on X. For an ultrafilter U on X write
\[
  T_U=\{t\in X:N_B(t)\in U\},\qquad R(U,V)\iff T_V\in U.
\]
In the **mutual extension**, two distinct ultrafilters are adjacent if both R(U,V) and R(V,U) hold. An induced representation of a graph means an injective map preserving both adjacency and nonadjacency. The base and vertex ultrafilters need not be the same for different representations unless this is expressly required.

Fix an integer $r\ge2$ and an infinite cardinal κ.

* There is one $r$-partite base of size κ with finite backward degrees whose mutual extension represents every $r$-colourable graph on at most $2^\kappa$ vertices. The representing ultrafilters can all be regular on a carrier of size κ and can all have any *one prescribed* free ultrafilter on the natural-number depth levels as their image. Even the two directed Fubini tests agree separately with the represented adjacency.
* No base of size κ, even without a clique restriction, can represent an induced matching larger than $2^\kappa$. Thus the preceding bound is exact even for bipartite targets.
* For every infinite λ there is a $K_{r+1}$-free graph of chromatic number exactly $r+1$ on λ vertices that requires at least λ base vertices in **every** induced mutual representation over a $K_{r+1}$-free base. In particular, with $r=3$ the small-base guarantee already fails at four vertex colours. The graph exhibiting failure is itself countably triangle-coverable.

## 1. One universal partite base

Use parts $X_i$ for $i<r$, each divided into levels of natural-number depth. At depth n in part i, add vertices with each finite predecessor set P drawn from strictly lower levels in the other parts. Join the new vertex to exactly P among previously created vertices, with no edges between vertices of one depth. For each such choice attach all tags
\[
  (D,H,s),\qquad D,s\in[\kappa]^{<\omega},\quad H\subseteq 2^D .
\]
At depth zero use $P=\varnothing$. There are κ vertices at every level of every part. Ordering first by depth and then arbitrarily well-ordering each level yields finite backward degrees. Every clique uses different parts, so the base is $K_{r+1}$-free.

Let G be a graph on at most $2^\kappa$ vertices with a proper colouring $i(v)<r$. Some or all target parts may be empty. Pick distinct binary strings $\eta_v\in2^\kappa$ for its vertices. Given a tag $(D,H,s)$, the *test for v* is whether $\eta_v\restriction D\in H$. Arbitrary prescribed truth values for finitely many distinct tests can be attained by one tag: take D containing a distinguishing coordinate for each pair of those strings, then take H to include exactly the required positive restrictions among them. For a test list of size zero or one the same argument works, with $D=\varnothing$ if desired. The component s remains entirely free.

For every vertex v and each $j\ne i(v)$ let $A_v^j\subseteq X_j$ be the points whose tag passes v's test. Fix a free ultrafilter p on $\mathbb N$. For a target vertex u of colour i, impose the following requirements on an ultrafilter $U_u$ on $X_i$. A negative requirement means that the complement *in this part* is included.

1. For any base vertex $y\in X_j$ with $j\ne i$, include $N_B(y)\cap X_i$ exactly when $y\in A_u^j$.
2. For each target vertex v with $i(v)\ne i$, include $A_v^i$ exactly when u and v are adjacent in G.
3. Include every fine cone $\{x\in X_i:\xi\in s(x)\}$ for $\xi<\kappa$, and every inverse image of a member of p under the depth map.

These requirements have the finite intersection property. In a finite list of tests of kind 1, let P be the positive tested vertices. Choose a level n in the intersection of the finitely many p-sets, beyond every vertex tested in kind 1. This is possible because p is free; with no p-sets use all depths. A vertex at this level with predecessor set exactly P then gives all required positive and negative values in kind 1. Choose its D,H to meet the independent finite requests of kind 2, and its finite s to contain the finitely many requested cone indices. This constructs an actual point of the intersection. Extend to an ultrafilter in ZFC, then push it from $X_i$ into X by inclusion.

The resulting depth image is exactly p, since it contains p. The κ fine cones are point-finite: any point lies in only the finitely many cones indexed by its s-tag. They witness regularity. Moreover any member Z of the ultrafilter meets every cone, so the finite tags over Z jointly cover κ. Thus every carrier has size at least κ and $X_i$ is a carrier of size exactly κ. In particular no representing ultrafilter is principal. Regularity here means a κ-indexed point-finite family of large sets on a κ-sized carrier; the construction does **not** assert that all resulting ultrafilters are isomorphic to a preassigned ultrafilter.

By kind 1, $T_{U_u}\cap X_j=A_u^j$ for $j\ne i$, and the trace misses $X_i$ because the part has no internal edges. Consequently for $i(u)\ne i(v)$, the statement $R(U_u,U_v)$ reduces to $A_v^{i(u)}\in U_u$, which is precisely adjacency by kind 2. For vertices of the same colour the trace intersection is empty, as required. Distinct vertices in different parts have disjoint ultrafilter carriers. If $u\ne v$ in the same part, choose another base part (it exists since $r\ge2$, whether or not that *target* colour is used). The independent-test calculation gives a base point there which passes u's test but not v's. Its neighbourhood distinguishes the two ultrafilters by kind 1. This proves inducedness, including isolated vertices.

## 2. Induced matchings bound the compression

Suppose the mutual extension of a base on X contains an induced matching with edges $(U_i,V_i)$ indexed by I. The map
\[
  i\longmapsto (T_{U_i},T_{V_i})
\]
is injective. Indeed, if two indices had equal trace pairs, $T_{V_j}\in U_i$ would follow from the edge at i, and $T_{U_i}\in V_j$ from the edge at j. The off-diagonal pair $(U_i,V_j)$ would then be an edge. For $|X|=\kappa$ infinite there are only $2^\kappa$ trace pairs. This bound makes no assumption of regularity, finite backward degree, partiteness or clique-freeness.

## 3. A graph of the very next chromatic number requires a full-size base

For infinite λ take vertices $a_i,b_i,y_i$ for $i<\lambda$. Put in all $a_i b_j$ with $i\ne j$, and the two edges $a_i y_i,b_i y_i$ for every i. No other edges occur in this graph L. It is triangle-free: after deleting the y's it is bipartite, and $a_i,b_i$ are not joined. It has chromatic number exactly three: the displayed three vertex classes colour it properly, and for distinct i,j,k it contains the five-cycle $a_i,y_i,b_i,a_j,b_k,a_i$.

Join L to a clique C of $r-2$ fresh vertices, using the empty clique if $r=2$. The resulting G has size λ, chromatic number $(r-2)+3=r+1$, and clique number $(r-2)+2=r$. In G let $S_i=C\cup\{a_i,b_i\}$. The vertex $y_i$ is a common neighbour of $S_i$, but for any $i\ne j$ the union $S_i\cup S_j$ contains the r-clique $C\cup\{a_i,b_j\}$.

In any induced mutual representation over a base B, denote the image of v by $U_v$. Since $R(U_{y_i},U_v)$ for each $v\in S_i$, the finitely many traces $T_{U_v}$ for $v\in S_i$ have a common point $t_i\in B$. If $t_i=t_j=t$ for distinct i,j, the base point t lies in the traces of all the ultrafilters on the displayed r-clique. This is impossible in a $K_{r+1}$-free base. Here is the finite selection argument: list its ultrafilters $U_1,\dots,U_r$. For step k choose $x_k$ in $N_B(t)$, in $N_B(x_\ell)$ for all $\ell<k$, and in $T_{U_m}$ for all $m>k$. All these are members of $U_k$: the first by the trace assumption, the second by preceding choices, and the last by the directed half of the mutual clique. Thus t and the $x_k$ form an actual $(r+1)$-clique in B; looplessness ensures that the points are distinct. Hence $i\mapsto t_i$ is injective, proving $|B|\ge\lambda$.

More generally, in any induced mutual representation over a $K_{r+1}$-free base B the sets $D_t=\{v:t\in T_{U_v}\}$, for $t\in B$, induce $K_r$-free graphs and cover **every finite vertex set with a common neighbour** in the sense that each such set lies wholly in some $D_t$. Finiteness is needed for the ultrafilter intersection. The family $(S_i)$ is an explicit obstruction to covering these demands by fewer than λ such sets. The bound λ is attained if arbitrary representations are permitted: use G itself as base and the principal ultrafilters. For the separate finite-backward-degree universality result, see [RegularFubiniUniversality.md](RegularFubiniUniversality.md).

These are absolute representation-size statements in ZFC. They require the host's clique bound in §3, and inducedness in §2. They do not prove the uncountable triangle-edge-palette existence assertion of Erdős 595.
