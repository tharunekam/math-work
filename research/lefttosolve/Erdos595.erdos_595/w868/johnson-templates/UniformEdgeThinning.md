# Uniform triangle-free thinning for edge-valued maps on finite subsets

**W868 research note, 7 December 2026.** Fix finite $k\ge1$, $m\ge k$, and $h\ge3$. There is a finite $N=N(k,m,h)$ such that for **every** $K_h$-free simple graph $G$ and every map
\[
e:[N]^k\longrightarrow E(G)
\]
there is an $m$-subset $W$ such that the entire set of edges $e([W]^k)$ is triangle-free. Neither $G$ nor the range of $e$ is required to be finite. The edge assignment need not be injective, definable, or determined by the order type of its arguments. On an infinite ground set there is a countably infinite such $W$.

In particular, fix three distinct $k$-subsets $A,B,C$ of any finite $[n]$. In a $K_4$-free graph no edge assignment on a sufficiently large $[N]^k$ can send all increasing images of $(A,B,C)$ to the three distinct edges of a triangle: apply the theorem with $m=n$ and $h=4$. This rules out a strategy for Erdős 595 that starts with a fixed finite tuple pattern of high weak chromatic number and tries to realize all its hyperedges as graph triangles. It says nothing against an arbitrary hypergraph with other sets of constraints.

## 1. Homogenize endpoint equality, not just adjacency

Orient each assigned edge arbitrarily and write its endpoints $f_0(t),f_1(t)$. Set
\[
M=\max\{m,3k,k\tbinom h2\},\qquad D=\operatorname{Bell}\!\left(2\tbinom{2k}{k}\right).
\]
The following explicit Ramsey-number bound suffices: $N=R_{2k}(M+2k;D)$, where $R_j(s;q)$ guarantees an $s$-point homogeneous set for every $q$-colouring of $j$-subsets. Colour each $2k$-subset by the full equality partition of its $2\binom{2k}{k}$ endpoint occurrences, listed according to the ordered positions. Take $M+2k$ homogeneous points and reserve their last $2k$ as a tail. On the first $M$ points $U$, all joint endpoint equalities for pairs of $k$-tuples depend only on their joint order type: extend the union of their supports to $2k$ points by appending tail elements. For the infinite version use ordinary infinite Ramsey on any countable increasing enumeration; inside an order of type $\omega$ there is always a sufficient tail.

Transfer these homogeneous comparisons to tokens $(i,t)$ with $i\in\{0,1\}$ and $t\in[\mathbb Q]^k$: two are equivalent when the table says that the endpoints are equal. This is an equivalence relation. Transitivity can be checked by sending the ordered union of the underlying supports of three tokens, at most $3k$ points, into $U$. The quotient graph $Q$ has these equivalence classes for vertices and the pairs $\{[0,t],[1,t]\}$ for edges. There are no loops, as is checked on one $k$-set. Nor can $Q$ contain $K_h$: choose one supporting $k$-set for each of its $\binom h2$ edges and map their joint ordered union into $U$. All endpoint equalities and inequalities are preserved, producing a $K_h$ in $G$. Conversely, **any** triangle in $e([U]^k)$ transfers to $Q$. It remains to show that $Q$ has no triangle. Reuse $f_i(t)$ for the two classes $[i,t]$ in this graph.

## 2. Identify the hidden endpoint coordinates

For either one of the functions $f$, call a coordinate *inessential* if varying just that coordinate within its permitted open interval leaves the value unchanged; otherwise call it essential. Any two distinct such replacements have the same joint order type up to reversing the comparison, so this definition is uniform over all tuples. Two tuples agreeing in their essential coordinates have the same value. To connect them by single-coordinate changes, first lower each tuple to their coordinatewise minimum, proceeding from left to right. The minimum is strictly increasing, and none of the changed coordinates is essential.

Conversely, if $f(a)=f(b)$, each essential entry $a_i$ occurs in $b$. Otherwise perturb $a_i$ slightly while preserving all comparisons with $b$ and all other coordinates of $a$; density and the finite number of entries allow this. The equality table still says $f(a')=f(b)$, contradicting essentiality. Moreover $a_i$ cannot occur in an inessential coordinate of $b$: change that coordinate alone to a fresh nearby rational, preserving $f(b)$, and apply the preceding observation. The same reasoning in the other direction shows that the sets of essential entries of $a,b$ coincide. Since the tuples are increasing, their essential subtuples are identical. This proves directly the needed special case of canonical equivalence for tuples.

If the two endpoint ranges are disjoint, $Q$ is bipartite and we are done. Otherwise choose $f_0(a)=f_1(b)$. The same perturbations, now using the cross-equality table, show that the sets of essential entries of $a$ for $f_0$ and of $b$ for $f_1$ coincide; write their common size as $d$. Every increasing rational $d$-tuple $s$ can replace that shared support by an order automorphism of $\mathbb Q$. The equality table gives one common endpoint value over $s$; the same-function result makes it independent of all unused coordinates. Different $s$ give different endpoint values. Thus the two endpoint ranges have one common injective parametrization $d:[\mathbb Q]^d\to V$: for fixed index subsets $I,J\subseteq[k]$,
\[
f_0(t)=d(t_I),\qquad f_1(t)=d(t_J).
\]
If $d=0$ all these endpoints are the same, impossible for an edge.

## 3. A single pair type with a triangle has arbitrarily large cliques

Suppose $Q$ does contain a triangle. The two endpoint ranges therefore intersect, and the parametrization above identifies the edges of $Q$ with **one unordered joint order type** of pairs of distinct $d$-tuples. Indeed $I,J$ are fixed, and every pair of the same type is obtained by an order automorphism of $\mathbb Q$ (equivalently insert unused rational coordinates in the required gaps). If pairs are oriented by lexicographic order, their oriented order type is fixed too.

List the three tuples forming the triangle in increasing lexicographic order. Their three increasing pairs all have this type. On $h$ formal copies of the $d$ coordinate positions, prescribe the internal order of a tuple and, for every earlier/later copy, this fixed joint type on all their coordinates, including equalities. The comparisons define a consistent total preorder: every triple of scalar positions uses at most three copies, so is witnessed, with those copies in order, by the three starting tuples. This checks transitivity and compatibility of equality. Embed the finite quotient linear order in $\mathbb Q$. It realizes $h$ distinct tuples with all pairs adjacent in $Q$, a contradiction.

Thus $e([U]^k)$ is triangle-free. Take any $m$ points of $U$ in the finite case, or use all of the infinite homogeneous $U$. No bound on the number of endpoint values or image edges was used.

**Why a bounded finite clique number matters.** The conclusion is false if “$K_h$-free” is replaced by “contains no infinite clique.” Take the countable, locally finite disjoint union of cliques with vertices $(d,a)$, $a<d<\omega$, adjacent exactly for distinct vertices in the same $d$-component. Send each triple $a<b<d$ to the edge $\{(d,a),(d,b)\}$. On every four-point set, the three triples containing its largest point $d$ supply the edges of a triangle. Thus even an infinite-clique-free, locally finite target can fail the conclusion already for $k=3,m=4$.

**Scope and attribution.** Finite Ramsey is applied only to finitely many endpoint-equality patterns. The coordinate argument above is the tuple equivalence principle of [Erdős–Rado canonical Ramsey theory](https://doi.org/10.1112/jlms/s1-25.4.249), proved here for these homogeneous tables. The final interpolation is related to W868's [OrderedTuples.lean](https://github.com/tharunekam/math-work/blob/78a9d7fe6fd60f0a0945db64dd67150b2db28b1f/research/math-fleet/workers/w868/experiments/OrderedTuples.lean); the present result first canonizes arbitrary endpoint values and proves a uniform thinning conclusion. No claim of priority or Lean verification is made for this written proof. The unrestricted Erdős 595 edge-colouring problem remains open.
