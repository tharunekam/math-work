# A finite triangle-free cover for graphs defined by pair order types

Fix a positive integer $k$, a linearly ordered set $L$, and **any** family $X$ of increasing $k$-tuples from $L$. Order the tuples lexicographically. For $A<B$, record all comparisons between $A_i$ and $B_j$, including equalities. Suppose membership of $AB$ in the edge set depends only on that record. Any union of pair types is allowed. If the resulting graph $G$ is $K_4$-free, its edges have a finite colouring with no monochromatic triangle.

For an edge $A<B$ of type $τ$, colour it by $τ$ and one additional bit. Set the bit to one exactly when there is a member $D$ of the chosen family with $A<D<B$ and both $AD$ and $DB$ of type $τ$.

Consider a triangle $A<B<C$ of a single pair type $τ$. The bit on $AC$ is one, witnessed by $B$. Suppose the bit on $AB$ were also one, witnessed by $D$. For every $i$, the comparisons of $A_i$ with $D_i$ and of $D_i$ with $B_i$ agree. Thus $D_i$ lies between $A_i$ and $B_i$, including the possibility of equality. For every $j$, both $A_i$ and $B_i$ compare to $C_j$ in the same way. The same comparison therefore holds for $D_i$. This proves $DC$ has type $τ$. All six pairs on $A,D,B,C$ are edges, contradicting the absence of $K_4$. Hence the colours on $AB$ and $AC$ differ.

The argument uses only members of the chosen family and requires no closure under embeddings. It also works for tuples of varying finite lengths by including the lengths of the two oriented endpoints in the colour. In any monochromatic triangle these ordered pairs of lengths force all three lengths to coincide. The resulting palette is countable. This excludes order-type-invariant graphs of finite tuples as witnesses for Erdős 595. Graphs whose adjacency varies within a single pair type are outside the hypothesis.

The fixed-length Lean development proves the endpoint comparison lemma, the finite-palette colouring and the exact countable-cover conclusion in the notation of Erdős 595. Its tuple map may take arbitrary values and the ordering on the vertex set may be any fixed linear ordering.

## Countably long tuples

Let each vertex now carry a countably long tuple. Suppose each ordered edge has a positive finite certificate. This means there is a prefix length $n$, which can depend on the edge, such that every ordered pair in the chosen family with the same comparisons on its first $n$ coordinates is also an edge. A finite test using scattered coordinates is included by choosing a prefix past the largest coordinate in the test.

For each $n$, retain all pairs whose $n$-coordinate pattern certifies adjacency. This subgraph inherits $K_4$-freeness and its edges depend only on the prefix pair pattern, so the fixed-length theorem gives it a finite triangle-free cover. Every edge of the original graph belongs to at least one of these subgraphs. Indexing a colour by the prefix length and its local colour gives a countable triangle-free cover of the whole graph. The formal statement also applies directly when adjacency is a countable union of predicates on finite pair patterns.
