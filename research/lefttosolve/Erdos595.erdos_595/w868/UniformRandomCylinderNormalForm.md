# Uniform finite-cylinder normal form for product-random witnesses

**Statement.** Suppose some product random forcing has a nonzero condition forcing a $K_4$-free graph on a ground vertex set with no countable triangle-free edge cover. Then either the ground model already has such a graph, or a product random forcing has a witness of the following form:

- Ground data consist of a graph $P_0$ on a ground set $V$, a well-ordered coordinate set $I$, a fixed finite width $k\ge2$, and one fixed nonconstant word $w\in\{0,1,*\}^k$. Each edge $e$ of $P_0$ has an increasing $k$-tuple of distinct coordinates $(i_0(e),\ldots,i_{k-1}(e))$.
- At each $i\in I$ the generic assignment is a two-bit word $z(i)$. Fix $\kappa(0)=00$, $\kappa(1)=01$, $\kappa(*)=10$. Keep the edge $e$ precisely when $z(i_j(e))=\kappa(w_j)$ for all $j<k$. All other pairs are always absent. Thus every individual possible-edge assertion is exactly **one cylinder on $2k$ fair bits**, with no infinite Borel test.
- For every assignment $z:I\to2^2$, the resulting graph $P_0[z]$ is $K_4$-free. A nonzero condition $q$ forces that the graph given by the generic assignment has no countable triangle-free cover. **The condition $q$ is separate from the edge predicates**; adjoining $q$ to each cylinder would destroy the stated normal form.

The converse is immediate: such a system with the stated forcing property is itself a product-random witness. The proof below stays inside the original product extension for the Ramsey argument, then projects to one of its coordinate factors. It does not produce an unconditional witness for Erdős 595.

## Finite ground certificates from arbitrary edge values

Write $B_e=p\wedge\|e\in E(G)\|$ for every ground pair of vertices, and let $P$ be the ground graph of pairs with $B_e\ne0$. The six edge values of any quartet have meet zero because $p$ forces $K_4$-freeness. We impose **no vertex support, overlap, colouring, or synchronization condition**.

For each edge of $P$ choose one finite partial binary assignment $f_e$ with
$$
\mu(B_e\mid[f_e])>11/12,\qquad m_e=|\operatorname{dom}f_e|.
$$
Approximate $B_e\cap[f_e]$ by a clopen set $Q_e=[f_e]\cap D_e$ to absolute error $<2^{-6m_e}/48$, where $D_e$ depends on a finite set $E_e$ disjoint from $\operatorname{dom}f_e$. Finite-coordinate clopens are dense in measure in the product probability algebra. To obtain the first cylinder, approximate a positive $B_e$ by a clopen set to error $<\mu(B_e)/30$ and use a highest-density atom of the finite partition. To obtain the second approximant, intersect a clopen approximation with $[f_e]$ and freeze the bits of $f_e$. All choices are ground choices. They need not describe the actual generic point.

Define a finite ternary prescription $t_e$ by recording the bits of $f_e$ and giving every coordinate of $E_e$ the label $*$. Choose a ground well-order of $I$. Reading $t_e$ in increasing coordinate order gives a finite word. Partition $P$ into countably many ground classes by that word. Within a class the total width $k$, word $w$, and number $m$ of binary symbols are fixed.

**Clique conflict.** In any such class the six prescriptions on the edges of a four-clique cannot be mutually compatible. Otherwise their binary centers have a common union $g$ of size $s\le6m$, and all six clopen events $D_e$ depend on coordinates disjoint from $\operatorname{dom}g$. Hence
$$
\mu(Q_e\mid[g])=\mu(D_e)=\mu(Q_e\mid[f_e]).
$$
On $[f_e]$ the absolute approximation error costs at most $2^m$ times the error, and on $[g]\subseteq[f_e]$ at most $2^s$ times it. Thus $\mu(B_e\mid[g])>11/12-2/48=7/8$ for each of the six edges. Their conditional intersection has measure greater than $1/4$ by the union bound, contradicting the zero meet. This is precisely the finite two-scale estimate used in [RandomResidualTernaryDescent.md](RandomResidualTernaryDescent.md), adapted from [Dow and Steprāns, Definition 2.1, Lemma 2.2 and Theorem 2.1](https://doi.org/10.4153/CMB-1994-007-7).

It follows already in the ground model that any one total assignment selecting prescriptions in a fixed class produces a $K_4$-free graph. This is a finite combinatorial property and remains true for every assignment in an extension.

## Independent columns in the original random extension

If $I$ is finite, its forcing is atomic; passing to an atom below $p$ gives the original witness in the ground model. For infinite $I$, choose a ground injection $b:I\times\mathbb N\times2\to I$. From the one canonical random bit assignment $r$ define countably many columns
$$
 z_n(i)=(r(b(i,n,0)),r(b(i,n,1))).
$$
No second forcing is used. For a fixed ground finite ternary prescription $t$ of width $k$, the probability that one column agrees with $\kappa\circ t$ is $4^{-k}$. Agreement events for different $n$ are independent, since they use disjoint blocks of bits. The probability that none of the first $N$ columns matches is $(1-4^{-k})^N$, tending to zero. The top Boolean value therefore forces that some column matches this $t$. This holds for every ground prescription, so the corresponding bounded universal assertion has Boolean value one, even if there are uncountably many coordinates or edges. It is not an assertion that a ground probability-one set arises by removing an uncountable union of null exceptions.

For each ground word $w$ and column $n$ let $H_{w,n}$ retain just the edges of that word class whose prescriptions the column matches. The clique conflict above forces every such graph to be $K_4$-free. The countably many graphs cover all of the possible graph $P$ in the original extension, hence cover $G$ below $p$. If each had a countable triangle-free cover there, restricting all the covers to $G$ and enumerating the pairs of indices would cover $G$. Thus some nonzero strengthening $q\le p$ forces one **fixed** $H_{w,n}$ to have no countable triangle-free cover: the existential quantifier ranges over a ground countable set.

## One coordinate factor suffices

The chosen $H_{w,n}$ depends only on the coordinate factor $J_n=b[I\times\{n\}\times2]$, canonically a product of two bits indexed by $I$. In this subalgebra let $q'$ be the least element above $q$. Every nonzero subalgebra condition $a\le q'$ has $a\wedge q\ne0$: otherwise $q\le\neg a$ would give $q'\le\neg a$. If such an $a$ forced a countable triangle-free cover of the graph in this subextension, that fixed cover would persist in the full extension below $a\wedge q$ because the vertices are ground and failures are witnessed by finite tuples. This contradicts $q$. Hence $q'$ in the one-column forcing already forces the Ramsey property. Relabel the column's coordinates by $I\times2$ to obtain the statement. The edge cylinders themselves were not restricted by $q'$.

## Boundary cases and what is still missing

If $k=0$, every edge in the selected class is retained by the empty prescription. If the fixed word is constant, assigning its single code to every coordinate realizes every prescription simultaneously, so the ground class graph $P_0$ itself is $K_4$-free. Since the forced Ramsey graph is a subgraph of $P_0$, any ground countable triangle-free cover of $P_0$ would persist and restrict to it. Thus $P_0$ is a ground witness. This includes every width-one class, even when the chosen two-bit code has different first and second bits. More generally the same conclusion holds whenever all class prescriptions admit a single common ground assignment.

Consequently, a product-random construction that introduced a first witness would need a mixed role word with at least two coordinate positions. The unresolved task is to produce a ground finite-prescription system with the clique conflict property and a condition forcing the uncountable triangle-colouring requirement, or to prove a further descent for such mixed systems. Nothing here asserts that an arbitrary possible graph remains Ramsey after another forcing. This is a written normal-form theorem, not a Lean proof of the forcing statement or a solution of the root.
