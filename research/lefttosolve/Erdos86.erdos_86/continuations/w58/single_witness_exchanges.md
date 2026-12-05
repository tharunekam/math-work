# Single-witness exchanges in maximum square-free cube graphs

Let $H$ be a saturated square-free subgraph of $Q_n$ with $E$ retained edges. A witness of a missing edge is a square whose other three edges are retained. Saturation means every missing edge has a witness. Let $t$ count the missing edges with exactly one witness. Every maximum graph satisfies saturation and the one-deletion exchange condition below.

## Exactly when one deletion permits two additions

For a retained edge $e$, let $R(e)$ consist of the missing edges whose unique witness uses $e$. The following statements are equivalent.

1. Deleting one retained edge and adding two distinct missing edges never yields a square-free graph.
2. For each $e$, either $|R(e)|\le1$, or every member of $R(e)$ meets the same endpoint of $e$, is transverse to $e$, and each pair has the other two sides of its common square retained after deleting $e$.

Distinct witness triples of the same missing edge are edge-disjoint, since two distinct squares sharing that edge have no other common edge. Thus $R(e)$ consists of exactly the originally missing edges that become addable after deleting $e$. Two such edges can be added together unless they lie in a common square whose other two edges survive. Two distinct cofacial edges specify their square uniquely.

To prove the star assertion, put $e$ in direction $k$. Each release is either parallel to $e$, or meets it at one endpoint. If a release $h$ is parallel, another release cofacial with both $e$ and $h$ would have to be one of the two joining sides of their square. Indeed, no site of the $(n-1)$-cube can be adjacent to both ends of a site edge, and a transverse edge must meet both parallel edges. Both joining sides are retained, so no second release is possible. Two transverse releases at different endpoints of $e$ could be cofacial only as opposite sides of one square with $e$. Each would then prevent the other's witness. All releases therefore meet the same endpoint. The pair condition gives the remaining two edges, and also proves the converse.

## Repeated releases force negative six-cycles

Let $C$ count the three-faces containing a six-cycle obtained by deleting two antipodal vertices of that face. In the standard fully frustrated signing the cycle is negative. Its coordinate word is $ijkijk$ up to relabelling and reversal, and reducing it by pairing repeated coordinates takes an odd number of interchanges of distinct coordinates.

Assume the equivalent conditions above. Every single-witness vacancy has a unique retained edge parallel to it in its witness square. These $t$ middle edges are distinct. Each releases its own vacancy only, and cannot be a transverse donor. For the other $M=E-t$ retained edges put $r_e=|R(e)|$. Since each vacancy uses two transverse donors,
$$
\sum_{e}r_e=2t .
$$

Suppose two releases meet at $x$ and share a donor in direction $k$. Let $i,j$ be their directions and write $x+i$ for the corresponding bit flip. The two witnesses and the two retained sides opposite $x$ give the cycle
$$
x+i,\quad x+i+k,\quad x+k,\quad x+j+k,\quad x+j,\quad x+i+j,\quad x+i.
$$
Its omitted vertices are $x$ and $x+i+j+k$. At each omitted vertex at most one incident spoke can be retained, since any two would complete a square with the rim. Hence the rim and its root determine the donor and the unordered release pair. A square-free three-face contains at most one rim. Two distinct omitted antipodal pairs have exactly two connecting edges, so the two corresponding rims have ten edges in their union. Counting each edge in two of the six square faces gives an upper bound of nine. There are at most two possible roots per rim. Therefore
$$
2C\ \ge\ \sum_e\binom{r_e}{2}\ \ge\ (3t-E)_+ .
$$
The last inequality uses $\binom r2\ge r-1$ and the nonnegativity of the sum. For $M>0$, set $q=\lfloor2t/M\rfloor$, $s=2t-qM$. The sharper discrete convexity lower bound for the sum is $M\binom q2+sq$. When $M=0$, necessarily $t=0$.

If there are no such negative six-cycles, all single-witness detours are pairwise edge-disjoint and $3t\le E$. This controls the absolute count of three-faces. A bound of order $E$ need not give a positive fraction of all three-faces.

## The number of labelled maximizers

Let $\mathcal M$ contain all labelled maximum square-free subgraphs of a fixed host $D\subseteq Q_n$, and draw $H$ uniformly from $\mathcal M$. Count in $t(H)$ only missing edges that belong to $D$. For $n\ge2$,
$$
\log_2|\mathcal M|\ \ge\ \frac{2\,\mathbb E t(H)}{n-1}.
$$

Fix the exterior of a square $F$. Every other square meets its edge set in at most one edge. Thus the host and the exterior simply prohibit particular sides of $F$. If at most three sides remain eligible, their union is the unique maximizing completion. If all four are eligible, the four ways to omit one side are exactly the maximizing completions. Each has equal conditional probability by uniformity. A realized square admits all four choices precisely when it is the unique witness of its missing host edge. Summing the expected conditional entropies in bits over all squares therefore gives $2\,\mathbb E t(H)$.

Order the host edges. By the chain rule, each conditional entropy is a sum of contributions from sides of the square, conditioned on the entire exterior and its earlier sides. This includes all earlier host edges. Dropping the other conditioning bounds each contribution by its entropy given the earlier host edges. Each edge occurs in $n-1$ squares. A second application of the chain rule proves the bound. In particular, if an average positive fraction of all cube edges are single-witness vacancies, there are at least $2^{c2^n}$ labelled maximizers for some fixed $c>0$.

More generally, conditioning on the exterior of any coordinate subcube gives the uniform law on maximum square-free subgraphs of its surviving internal host. Any crossing square has at most one interior edge, so exterior conflicts again amount to individual vetoes. Replacing an optimal filling by any other optimum preserves the total edge count.

## Finite verification

Run `node single_witness_exchanges.js` and compare stdout with `single_witness_exchanges.json`. The program tests the structural criterion against actual edits on all saturated graphs through $Q_3$ and all eight $24$-edge maximizers of $Q_4$. It independently enumerates the latter by joining two three-facets with all compatible rung sets. The $54$-edge $Q_5$ mask `e9c7e73e53ed6fdef679` is exchange-stable, has exactly two single-witness vacancies, one colliding donor pair, and nine negative six-rims. It exercises the collision bound on a graph below the global maximum.

The entropy replay exhausts every subhost of $Q_2$ and $Q_3$, enumerates its maximizers, and verifies the conditional completion classes and entropy bound, the latter by integer exponentiation. The $4096$ three-cube subhosts give $41544$ conditional classes, including $1212$ with four completions. The unrestricted cofinal sparse-vacancy obligation remains open.
