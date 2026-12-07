# The minimum size of a two-end obstruction with an exactly precoloured history

A triangle-free precoloured graph on $\aleph_1$ vertices can have the following property. Its colouring extends over either of two new vertices individually, and over both while their joining edge is absent. After that single edge is inserted, the same old colouring has no extension. The full graph is $K_4$-free and admits three triangle-free edge layers. No countable history has this property. More generally, the construction below realizes all allowed lists on the edges of any exterior graph $B$, with final cardinality at most $\max(|V(B)|,\aleph_1)$.

## A fixed rim that survives thinning by its first coordinate

Let $U$ be the graph of increasing triples of countable ordinals. Two triples $a,b$ are adjacent when, in one of their two orders,
\[
a_0<a_1<b_0<a_2<b_1<b_2 .
\]
This specialization of Erdős and Rado's construction is triangle-free, has cardinality $\aleph_1$ and has no proper countable vertex colouring. The cofinal-colour proof appears in [ContinuumFixedRim.md](ContinuumFixedRim.md). Each fibre of $a\mapsto a_0$ is independent. For every uncountable $S\subseteq\omega_1$, the increasing bijection from $\omega_1$ onto $S$ gives an induced copy of $U$ on the triples from $S$. [Erdős and Rado, 1960](https://www.renyi.hu/~p_erdos/1960-01.pdf)

Let $T=U\times\omega_1$ be Moore's independently blown-up fixed labelled rim from [FixedLabelUnrestrictedRim.md](FixedLabelUnrestrictedRim.md). Its graph adjacency comes from the $U$ vertices. Its edge label $d$ depends only on the two fibre ordinals, with a fixed value on equal ordinals. Moore's rectangular partition theorem guarantees that every $a:V(T)\to\mathbb N$ has an edge $vw$ with $a(v)=a(w)=d(vw)$. Indeed, for every $u\in U$ take a colour on an uncountable subset of its $\omega_1$ fibre. Adjacent $u,v$ with the same selected colour exist by uncountable chromatic number, and an appropriately labelled edge between the two uncountable fibre subsets exists by Moore's theorem. [J. T. Moore, Theorem 1.1](https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf)

Tag $(a,\alpha)\in T$ by $a_0$. A tag fibre is independent. For each uncountable $S\subseteq\omega_1$, the portion of $T$ whose tags belong to $S$ contains an induced **label-preserving** copy of all of $T$. Apply the increasing bijection to all three coordinates of $a$ and keep $\alpha$ fixed. This preserves the relative order defining adjacency as well as the actual Moore label.

## A single private copy for each competing colour

The uncompressed construction and its checked logical extension criterion appear in [ExactHistoryEdgeLists.md](ExactHistoryEdgeLists.md). For a forbidden colour $n$ and an exterior endpoint, take independent guards $a_\delta$, $\delta<\omega_1$. For every $j\ne n$, use just one disjoint copy $T_j$ of $T$, with its internal edge labels transported from $\mathbb N$ to $\mathbb N\setminus\{j\}$ by a bijection. Connect each private vertex to its own tag guard by an edge labelled $j$. Each guard's neighbours in a private copy form an independent tag fibre, so the resulting old graph is triangle-free.

An adapted assignment can give every guard colour $n$ and every private vertex in $T_j$ colour $j$. Conversely suppose an adapted assignment uses $j\ne n$ at an uncountable set of guards with tags $S$. Every private vertex in $T_j$ above $S$ then has to avoid $j$ along its guard edge. The preceding label-preserving copy gives an adapted assignment to the full original rim after undoing the bijection, a contradiction. For each $j\ne n$ only countably many guards use $j$. All but countably many guards therefore use $n$.

For each exterior edge $uv$ and each of its forbidden colours $n$, give the two endpoints separate private systems sharing their guards, as in the uncompressed construction. The two co-countable sets of guards whose spokes have colour $n$ intersect. Thus $uv$ cannot be coloured $n$. Conversely the canonical constant assignments on guards and private copies extend every triangle-safe exterior colouring that avoids the specified lists. Each such pair of systems has cardinality $\aleph_1$. The clique and coverability proofs from [ExactHistoryEdgeLists.md](ExactHistoryEdgeLists.md) apply verbatim. Only guards can belong to the common old neighbourhood of two distinct exterior vertices, and the two private systems have no edges between them.

## Optimality for one exterior edge

Take the exterior graph $K_2$ and forbid every natural colour on its edge. Both systems admit the canonical spoke assignments, even simultaneously with the joining edge omitted. The missing colour on that edge gives the required $\aleph_1$-sized obstruction.

For the lower bound, suppose the old vertex set $W$ is countable and its prescribed edge colouring is triangle-safe. Fix an injection $i:W\to\mathbb N$. At one new vertex assign $2i(w)$ to its spoke to $w$ whenever present. At the other assign $2i(w)+1$. A triangle at a single new vertex has two distinct spoke colours. A triangle through both new vertices has one even and one odd spoke. Any prescribed colour on the new joining edge therefore extends. This works for arbitrary old graph and arbitrary incidences. Thus $\aleph_1$ is the exact minimum in ZFC.

The cardinal bound uses Moore's ZFC theorem. The ordinary Lean module for the unbounded-size construction uses a separate elementary fixed-rim argument. Its receipt verifies the arbitrary-list realization; it does not verify Moore's theorem or this sharp cardinal bound. A first witness to Erdős 595 would additionally require restrictions arising under every countable triangle-avoiding colouring, rather than a prescribed colouring of the old edges.
