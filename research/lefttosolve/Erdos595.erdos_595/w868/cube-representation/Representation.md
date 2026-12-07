# Representing Erdős 595 on a full binary cube

Fix an infinite cardinal $\kappa$. Every simple graph $G$ on at most $2^\kappa$ vertices has an induced copy in a graph $H$ on the **entire** cube $2^\kappa$ with all of the following properties. Adjacency depends only on the coordinatewise comparison signs of the ordered pair. Four-clique exclusion is equivalent for $G$ and $H$. For every palette $C$, including finite and empty palettes, $G$ has a cover by $C$-indexed triangle-free graphs exactly when $H$ does.

The cardinal bound allows $G$ to be as large as the cube itself. In particular the registered Erdős 595 existence assertion, including infinitude and the original countable-cover definition, is equivalent to its restriction to these full-cube comparison graphs. The kernel-checked equivalence leaves the existence of a witness open.

## Finite coordinate tests

Choose distinct binary strings $x_v$ of length $\kappa$ for the vertices of $G$. Index new coordinates by all finite sets of requirements $(i,b)$ on a string. There are $\kappa$ coordinates. Encode $v$ by the set $B_v$ of tests satisfied by $x_v$.

Given a finite set $S$ of vertices and $v\in S$, take for each $w\in S\setminus\{v\}$ one bit where $x_v$ and $x_w$ differ. The test requiring all these bits to have their values in $x_v$ belongs to $B_v$ and to none of the other codes in $S$. This also works when $S$ is a singleton, using the empty test.

Two different cube configurations $A,B$ are adjacent if their ordered pair of difference sets $(A\setminus B,B\setminus A)$ is exactly the ordered pair of difference sets for $(B_u,B_v)$ for some directed base edge $uv$. These are precisely the negative and positive comparison coordinates. Reversing both pairs gives the symmetric adjacency. Finite isolation applied to $\{u,v,x,y\}$ proves that an adjacency between $B_x$ and $B_y$ represents the edge $xy$ itself.

## Projecting a finite graph

For each edge of a finite configuration in the cube, choose a base edge that supplies its comparison signs. Collect the finitely many endpoints into $S$. For each $v\in S$ choose an isolating coordinate $i_v$ as above. Project a cube point $A$ to $\{v\in S:i_v\in A\}$. A selected edge with label $u\to v$ now removes exactly $u$ and adds exactly $v$. Thus it maps to an actual edge of the token graph of $G$, with the prescribed label retained.

At a fixed configuration in a token triangle, write its two incident exchanges as $(r,s)$ and $(t,u)$, with the removed token first. If the two neighbours are adjacent then either $r=t$ and $s,u$ are adjacent in $G$, or $s=u$ and $r,t$ are adjacent in $G$. In a token four-clique the three neighbours of one vertex therefore share the same removed token or the same added token, since distinct exchanges cannot share both. The common token together with the three opposite tokens forms a four-clique in $G$. This classification includes arbitrary infinite subsets. For finite graphs with a fixed number of tokens the star and top classification is Theorem 8 of Fabila-Monroy, Flores-Peñaloza, Huemer, Hurtado, Urrutia and Wood. [Token Graphs](https://doi.org/10.1007/s00373-011-1055-9)

Apply the projection to a prospective four-clique. It would give a token four-clique and then a base four-clique. The induced copy proves the converse. For a triangle-free cover of $G$, apply the same cube rule separately to each layer. A triangle in any lifted layer would project to a token triangle of that layer and then to a base triangle. The lifted layers cover every cube edge by its defining base edge. Restricting any cover of $H$ to the induced copy proves the reverse implication.

If the least cardinality of an Erdős 595 witness exists and equals $\lambda$, the least infinite number of binary coordinates for a sign-invariant full-cube witness is consequently $\min\{\kappa\ge\aleph_0:2^\kappa\ge\lambda\}$. The lower bound counts vertices; the upper bound is the representation theorem.

## Formal verification

The ordinary files `TokenGraph.lean`, `CubeFiniteProjection.lean`, `CubeCylinders.lean` and `CubeErdosCriterion.lean` are recorded at commit `b5d12287933f86555e10f20b5ec36017c0c98276`. The final theorem is `W868.CubeCoding.root_iff_full_cube`. The supplemental checker accepted all 23 axiom reports with zero warnings or errors. Its exact read-back input SHA-256 is `e74069201c849750d9f761f37e7991473505bec973d7485b2027dae05c25e1ac`. The ordinary source for the last module imports the pinned original Erdős 595 definition. A separate native checker has been requested on the exact repository toolchain, in run 47801711677.
