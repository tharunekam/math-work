# Optimal repair for bounded pair-codegree

Let $G$ be a 3-uniform hypergraph on $n$ vertices in which every pair belongs to at most $\Delta$ edges. If $n\ge 6\Delta$, deleting every edge is an optimal way to eliminate both tetrahedra and four-sets spanning exactly one edge. If $n>6\Delta$, the empty graph is the unique optimum. These estimates also hold when the input contains tetrahedra.

## Retained edges

Write $S=G\cap H$ for the retained edges and $A=H\setminus G$ for the insertions. Suppose every four-set in $H$ spans a number of edges different from one. Write $d_F(p)$ for the number of $F$-edges containing a pair $p$.

Fix $e\in S$. Every vertex $v$ outside $e$ extends some pair of $e$ to an edge of $H$. Indeed, $e\cup\{v\}$ contains $e$ and must contain a second edge, which must contain $v$. The edge $e$ itself contributes once to each of its three pair degrees. Consequently $\sum_{p\subset e,\,|p|=2}d_H(p)\ge n$. Summing over retained edges gives

$$
 n|S|\le \sum_p d_S(p)d_H(p)\le \Delta\sum_p d_H(p)=3\Delta|H|=3\Delta(|S|+|A|).
$$

If $\Delta>0$ and $n\ge6\Delta$, then $|S|\le|A|$. The edit cost $|G|-|S|+|A|$ is therefore at least $|G|$, and $H=\varnothing$ attains equality. For $n>6\Delta$, a positive number of retained edges forces $|A|>|S|$. With zero retained edges, equality forces zero insertions. For $\Delta=0$ the input is empty, and edit distance zero uniquely determines the target.

## Singleton four-sets in the input

For an edge $e\in G$, at most $\sum_{p\subset e,\,|p|=2}(d_G(p)-1)$ outside vertices complete a four-set with a second input edge. Every singleton four-set is counted once, at its unique input edge. Thus its total count $b(G)$ satisfies

$$
 b(G)\ge n|G|-\sum_p d_G(p)^2\ge(n-3\Delta)|G|.
$$

The first inequality keeps the full pair-degree distribution.

## Equality and strict improvement

Take three vertex parts, each split into a heavy class of size $a$ and a light class of size $b$, where $a\ge b$ and $a>0$. Let $H$ contain every triple meeting all three parts. A four-set meeting all three parts contributes exactly two edges, and every other four-set contributes zero. Let $G$ retain the triples using an even number of light classes. The maximum pair-codegree is $a$, attained by a pair in two different heavy classes. The deletion and insertion costs are

$$
 |G|=a^3+3ab^2,\qquad |H\setminus G|=3a^2b+b^3.
$$

For $a=b=\Delta\ge1$ the input has $6\Delta$ vertices. Both targets attain the optimal cost $4\Delta^3$. The retained-edge bound also attains equality. For $a=\Delta$, $b=\Delta-1$, there are $6\Delta-3$ vertices and the two costs differ by $(a-b)^3=1$. The complete tripartite target costs one edit less than deleting all edges. At $\Delta=1$ this is a single triple on three vertices. The examples leave open whether deleting all edges is always optimal at $6\Delta-2$ and $6\Delta-1$ for general $\Delta$.

## Reproduction

Run the following command from the problem directory.

    node verification/codegree_repair_census.mjs

The script visits every labelled 3-graph through six vertices and checks both singleton lower bounds. It tests the local retained-edge covering inequality on every graph with no singleton four-set. It computes all distances to clean targets through five vertices and does this for every input with $6\Delta\le n$ on six vertices. It also builds both parity examples at six values of $\Delta$ from 1 through 16. The six-vertex distance sweep makes 1,567,464 comparisons and finds 30 nonempty targets that tie the empty target's optimal cost. The separately verified registered Lean submission proves qualitative removal.
