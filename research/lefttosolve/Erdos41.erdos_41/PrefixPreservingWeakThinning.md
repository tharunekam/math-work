# Prefix-preserving thinning of a six-distinct weak triple set

Every finite or infinite weak $B_3^*$ set $A\subset\mathbb N$ contains a set $C$ such that for every $N$
\[
                   |C\cap[0,N]|\ \ge\ |A\cap[0,N]|/310 .
\]
All unordered pair sums in $C$, including doubles, are unique. All unordered triple sums formed by three distinct elements in $C$ are unique. Thus the only remaining full-$B_3$ issues involve disjoint multisets with actual repetition on at least one side. This thinning preserves any positive normalized lower density.

The structural counting arguments in [WeakTripleTwinStability.md](WeakTripleTwinStability.md) use finite witnesses only and hold in the infinite set too. Define three classes of edges in an auxiliary simple graph on $A$.

* Include every edge of every unsigned difference with at least 16 occurrences. These rich difference edges form a single matching across all such directions, contributing degree at most one.
* Include all unordered pairs of different elements in a pair-sum class of multiplicity at least three. The nine-class incidence lemma and disjointness within a class give degree at most nine.
* For each four-element support of a pair sum with exactly two representations and with no rich difference among its vertices, include all six graph edges on the support. Each vertex belongs to at most 48 such supports, contributing degree at most 144. Indeed, fixing one incident such support, every other proper parallelogram support through the vertex intersects the fixed support in a second vertex. The codegree at each of its three other vertices is at most $1+15$ in the two-representation family.

The combined graph has maximum degree at most 154. Read the old vertices in increasing order, retaining each unless adjacent to an earlier retained vertex. Every rejected vertex in a prefix can be charged to an earlier retained vertex in the same prefix, which receives at most 154 such charges. The independent set $B$ thus keeps at least $1/155$ of each prefix. Given two distinct unordered pairs of different vertices of $B$ with the same sum, the pairs would be disjoint. If their old sum class has multiplicity at least three the second graph rule excludes them. If it has multiplicity two and its support contains a rich difference, the first rule excludes it. Otherwise the third rule excludes it. Thus all pair sums of two different elements of $B$ are unique.

A repeated three-term arithmetic progression in $B$ would have distinct endpoints. For each middle vertex $x$ there is at most one pair $u<x<v$ of endpoints, by the uniqueness of sums of different vertices. Join $x$ only to the larger endpoint $v$ when this pair exists. Each vertex has at most one outgoing edge toward a larger vertex. Apply the same increasing greedy selection to this directed graph, rejecting a vertex only for an earlier retained predecessor pointing to it. Each retained vertex now receives at most one later rejection, so the surviving $C$ keeps at least half of every prefix of $B$. No nontrivial three-term progression remains; consequently a double $2x$ cannot coincide with a different proper pair sum. Equality between two doubles identifies the vertex in the integers. This gives ordinary $B_2$.

If two different three-element subsets of $C$ had equal sums, they would meet by the inherited six-distinct condition; cancel one common vertex and use pair-sum uniqueness. The proof gives a single set controlling every prefix simultaneously. It does not extend the conclusion to triple sums with repeated entries on disjoint supports.
