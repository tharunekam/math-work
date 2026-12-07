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


## 4. One common ultrafilter for an individual target of size up to $2^\kappa$

The first construction chose its ultrafilters separately. In fact, if the regular ultrafilter is allowed to depend on the supplied G, they can all be injective images of **one** ultrafilter D, at the same prescribed free depth p, for every infinite κ. Add one arbitrary $\kappa$-valued clock to each base atom, retaining all predecessor and test options. This is still a single base of size κ, fixed independently of G and p.

Let K be a set of cardinality κ encoding every pair $(P,\tau)$, where P is a finite subset of the already constructed base and $\tau=(D_0,H)$ is any test tag from §1. The clock tag is not part of this payload. Use the common index set
\[
  J=\{(n,s,F,q):n<\omega,\quad s,F\in[\kappa]^{<\omega},
                       \quad q:2^F\longrightarrow K\}.
\]
Its size is κ: the table q has a finite domain. Fix an injection from J to the base clock alphabet. At index j and target vertex u, read the payload $q(\eta_u\restriction F)=(P,\tau)$. Define $\phi_u(j)$ to be the atom of colour part $i(u)$ at depth n with clock j, test tag τ, empty spare s-tag, and predecessor set obtained by retaining from P precisely the lower-depth vertices in the other parts. This defines every $\phi_u$ before choosing the ultrafilter; it is injective because the clock is injective.

Keep the same predetermined trace requests $A_v^i$ from §1. On the **single** J require the following sets to belong to D:

* for every u and every base $y\in X_j$, $j\ne i(u)$, the indices at which $N_B(y)\ni\phi_u$ has the prescribed truth value $y\in A_u^j$;
* for every u,v in different target colour parts, the indices at which $\phi_u\in A_v^{i(u)}$ has the prescribed truth value $G(u,v)$;
* every index cone $\xi\in s$ and every depth inverse image $n\in C$, $C\in p$.

For finite consistency, choose one depth satisfying the p-conditions and above every mentioned base vertex. Include all requested cone indices in s. For each of the finitely many u at which tests are imposed, independently prescribe a payload: let P be its finite list of positive base neighbours, and choose τ to realize its finitely many target-test truth values. These choices are compatible within each u because duplicate requests have identical prescribed values. Now select F distinguishing the finitely many distinct strings $\eta_u$ and put the chosen payloads into the corresponding cells of q; fill other cells arbitrarily. This single index satisfies the whole finite list. Note that F, which separates the finite list of *payload recipients*, need not be any of the finite sets $D_0$ used inside a payload's target test.

Extend to D. The fine cones and depth conditions make D regular uniform on J, with depth image p. Its pushforwards $U_u=(\phi_u)_*D$ now satisfy exactly the trace and directed adjacency identities of §1. They are distinct by the same independent-test argument. Transport D to κ by a bijection if desired. The image of each $\phi_u$ has a complement of size κ in the whole base (it misses all other parts); consequently any two of these injections are carried to each other by a permutation of the base. This is a single permutation orbit of ultrafilters, intersected with the prescribed depth fibre. The permutations need not be graph automorphisms.

For $\lambda=2^\kappa$ this characterizes the extra quantifier “one D for all targets”: a regular D whose orbit in this fixed base and depth fibre contains induced copies of **every** r-colourable graph of size at most λ exists if and only if there exists an ordinary induced-universal r-colourable graph of size λ. In one direction apply the construction once to the ordinary universal graph. In the other, there are at most $\kappa^\kappa=2^\kappa$ injections from κ to the base. The graph on their distinct ultrafilter images in the given fibre is r-colourable, since any ultrafilter chooses exactly one of the finitely many base parts, and images choosing the same part are never adjacent. Pad with isolated vertices if necessary. This equivalence is not an assertion that such ordinary universal graphs always exist.

## 5. A prescribed regular ultrafilter works through $\kappa^+$ when κ is regular

Now suppose κ is an infinite **regular cardinal**, D is any specified regular uniform ultrafilter on κ, and $h:\kappa\to\omega$ has free image p under D. Every r-colourable graph G of size at most $\kappa^+$ is induced in the same D-orbit and depth fibre. Unlike §4, D is given *before* G. Under $2^\kappa=\kappa^+$ this reaches the sharp size bound of §2. Add to the base tags both a clock and a channel, each ranging over κ. The very same tagged base can be used throughout §§1–5 (unused tag components may be fixed to zero).

Index the target in an initial segment of $\kappa^+$. Choose functions $f_v:\kappa\to\kappa$ such that $f_u(\xi)<f_v(\xi)$ on a tail for every $u<v$. Recursively enumerate the at most κ predecessor functions in an enumeration indexed by a subset of κ. At coordinate ξ take the supremum of their successor values over enumeration indices strictly below ξ, or zero for an empty list. It is below κ by regularity, and eventually strictly greater than each individual predecessor. For κ equal to $\aleph_0$, all these suprema are finite.

For a target v and base part j different from $i(v)$, redefine $A_v^j$ by the following deterministic rule on a base atom whose clock is ξ and channel k:

* if $k>f_v(\xi)$, use the independent τ-test for v from §1;
* otherwise, among earlier vertices u of part j with $f_u(\xi)=k$, take the first in a fixed enumeration of these predecessors of length at most κ and output the edge bit $G(u,v)$; output false if there is no such u.

For each *fixed* $u<v$ in part j, on a tail of clocks we have $f_u(\xi)<f_v(\xi)$ and the second clause at channel $f_u(\xi)$ returns exactly $G(u,v)$. Indeed there are fewer than κ vertices of higher priority than u in the enumeration, and each of their functions is eventually distinct from $f_u$. By regularity of κ the union of these fewer than κ bounded exception sets is bounded. Uniformity of D makes every tail D-large. This conclusion is separate for each ordered pair; it does not require one tail good for all pairs.

Construct $\phi_u(\xi)$ at depth $h(\xi)$, in part $i=i(u)$, with clock ξ and channel $f_u(\xi)$. It must meet two sorts of requests: the prescribed neighbourhood bit for each base point y outside part i (use the already defined $A_u^j$), and the prescribed adjacency bit in $A_v^i$ for each earlier v outside part i. There are at most κ requests in total at this u. Assign each to a different member of a κ-indexed point-finite regularizing family in D. At ξ consider just the finitely many requests whose member contains ξ. Discard active base points y not strictly below $h(\xi)$; put the remaining positive base points, and no others, into the predecessor set. Discard active earlier v for which $f_u(\xi)\le f_v(\xi)$; realize the remaining desired target bits using the independent τ-test. These two finite choices concern different components of one base atom. For each individual request the active set is D-large; its discard set is D-small, by freeness of p in the first case and eventual domination in the second. Thus every required bit holds D-almost everywhere.

The clock makes every $\phi_u$ injective. Its pushforward has trace $\bigcup_{j\ne i(u)}A_u^j$ by the base-neighbour requests. For an earlier target v, membership in $A_v^i$ has its correct bit by the construction of $\phi_u$; for a later v it has its correct bit on a tail by the second clause defining $A_v^i$. Both directed tests therefore recover G. Images of distinct same-part vertices have disjoint carriers modulo the corresponding filters: outside a bounded set of clocks their channels are different, so the intersection of their ranges is small along D. Different parts still separate images immediately. The depth image is identically p. This proof needs no goodness assumption on the supplied D; the bounded-exception argument is precisely where regularity of the cardinal κ is used.

## 6. The guarantee is by chromatic number, not a prohibition on all higher-chromatic targets

The positive constructions also work if the target G maps homomorphically to some $K_{r+1}$-free template T of size at most κ. Use a part per template vertex and permit neighbours only across template edges. The resulting base maps back to T and is $K_{r+1}$-free. Requests for nonadjacent template parts are identically false and need not be imposed. For injectivity in §§1 and 4 each used part should have a permitted partner; attach a private leaf to each isolated template vertex first, with no new target vertices in these auxiliary parts. This does not create a clique of size $r+1$. The bounded number of parts keeps the base size κ. These bases, which need not themselves be r-colourable, embed depth by depth into the fixed general $K_{r+1}$-free base with κ clones for every finite $K_r$-free predecessor set. Pushing all representing ultrafilters along such an induced embedding does not affect either directed test, since the filters concentrate on the embedded base.

In the opposite direction the probe in §3 cannot even map *homomorphically* into a smaller $K_{r+1}$-free graph. Indeed map the target vertices to principal ultrafilters on that smaller graph: the argument using $S_i$ required only images of edges, not preservation of nonedges or prior injectivity. Thus failure of small clique-free homomorphic images by itself does not force a large triangle-edge palette.

These are absolute representation-size statements in ZFC. They require the host's clique bound in §3, and inducedness in §2. They do not prove the uncountable triangle-edge-palette existence assertion of Erdős 595.
