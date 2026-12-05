# Every fixed W01 two-ball filling of the degree 2, 3, 5 Moore disks has a physical unit

Take the genuine relative triangulations of W01's two-ball construction in its `TWO-SHEET-FIXED-TRIANGULATION.md`. The target circle, the triangulated degree 2, 3 and 5 disks, the normalized attaching spheres, and the two three-ball interiors can all be kept fixed. Every such complex has a full-column unit minor of its signed top boundary. The complementary set of triangular rows gives an integral spanning two-tree. The argument uses only the data at one target edge with distinct endpoints and distinct physical sectors. In particular it imposes no upper bound on circle length, no collar or tile-dual girth condition, and no prior completion of the graph.

## Actual matrices obtained from ordinary tree cuts

Choose an edge of the target circle as in W01. Its two, three and five distinct target triangles give ten physical rows, labeled $A_0,A_1,B_0,B_1,B_2,C_0,\ldots,C_4$. Orient the two balls coherently, orient the ten rows by the old sheets, then change the signs of the physical $B,C$ rows. On these rows the two oriented ball totals give the positive columns
\[
 b_1=(11,11,4,4,4,2,2,2,2,2),\qquad
 b_2=(18,18,7,7,7,3,3,3,3,3).
\]
A lift of the chosen edge is on the interface of an $A$ occurrence and a $B$ or $C$ occurrence. The tetrahedra containing the lifted edge form a connected path, with its actual triangles at the two ends. Distinct such paths are disjoint in their tetrahedra by nondegeneracy in the genuine relative quotient. Consequently one path contributes the mark $e_i+e_j$, where $i$ is one of two $A$ sectors and $j$ one of the eight negative sectors. All tetrahedral incidences on the ten physical rows occur at these ends. There are 22 marks in the first ball and their sum is $b_1$.

Start with the 22 disjoint connected clusters of tetrahedra in the first ball given by its marked paths. Repeatedly attach an unassigned tetrahedron to any adjacent cluster. The normalized ball facet graph is connected, so this produces a partition into 22 connected clusters, each carrying exactly one mark. Pick a spanning tree inside each cluster, then pick an arbitrary tree connecting the clusters in their contracted graph, with one actual ordinary facet for each tree edge. Also take a tree of the whole second ball. Each selected ordinary facet is a physical row with two opposite unit incidences.

Omit any set of $t$ edges of the tree on the marks. The retained tree rows pivot integrally, leaving the $t+1$ connected first-ball components and the one second-ball component as columns. Their entries on the chosen physical rows are exactly their total mark sums. Orient the mark tree from a root. By unimodular column operations the $t+1$ first-ball columns become $b_1$ and the subtree sum on the far side of every omitted edge. For example, order the components by ancestry; each subtree sum is its own component plus the descendant components, a triangular base change with unit diagonal. Either side of each cut may instead be used by subtraction from $b_1$. The union of the retained ordinary pivots and any $t+2$ distinct physical sector rows therefore gives a full-column unit when those rows cut out a unit of $[b_1,b_2,v_1,\ldots,v_t]$. This is valid simultaneously for nested or disjoint cuts. If a test writes the same actual cut twice, the columns coincide or are complementary modulo $b_1$ and the determinant is zero.

## The tree classification

An $AB$ leaf gives a unit with its leaf column and the two ball totals. After permuting sectors the three selected rows are $A_0,B_0,C_0$ and the determinant is
\[
 \det\begin{pmatrix}11&18&1\\4&7&1\\2&3&0\end{pmatrix}=1 .
\]
If two $AC$ leaves use the same $A$ sector and different $C$ sectors, take both leaf cuts. The rows $A_0,B_0,C_0,C_1$ after sector relabeling give
\[
 \det\begin{pmatrix}11&18&1&1\\4&7&0&0\\2&3&1&0\\2&3&0&1\end{pmatrix}=1 .
\]
Thus in a hypothetical failure all leaves are $AC$, each $A$ sector occurring with at most one fixed $C$ sector among leaves. Each $C$ sector occurs only twice in the whole first ball. There are at most four leaves.

For a tree with two leaves orient the path from an endpoint of type $g=A_0+C_0$. Examine its first three successive prefix vectors. For a new prefix $v$ with preceding vector $u$, test the actual square row minors containing the two ball totals and any of the column lists $(v)$, $(g,v)$ or $(u,v)$. Each accepted unit corresponds to real cuts. Enumerate the 16 choices for the next mark, discarding coordinate vectors exceeding $b_1$. The numbers of distinct surviving prefix vectors for lengths one, two and three are $1,6,0$. The full path has length 22, so all three possible cut positions exist.

For a tree with three or four leaves, both $A$ sectors occur and must have distinct $C$ sectors. Otherwise the common $C$ sector has only two available marks. Relabel the two actual leaf types as $g=A_0+C_0$, $h=A_1+C_1$, and root the tree at one chosen leaf $g$. Every nonroot subtree has at most three children because each outgoing branch contains a distinct nonroot leaf. Its vector lies coordinatewise below $b_1-g$.

Start the possible nonroot subtree vectors with the two singletons $g,h$. Test every unordered multiset of one through three allowed children and each of the 16 possible marks for their parent. Write $v$ for the sum of the child vectors and parent mark. Discard $v$ if it exceeds $b_1-g$. Discard a construction if any physical row minor with the two ball totals is a unit in any of the following cut lists:

* the parent cut $v$, together with any subset of the two fixed leaf cuts $g,h$;
* any two different child cuts;
* a child cut together with the parent cut.

Structural induction shows the resulting closed set contains every nonroot subtree of a tree without a physical unit. The closure has only the five vectors
\[
 g,\quad h,\quad 2h,\quad A_0+A_1+2C_1,\quad g+h .
\]
The first round adds three vectors and the second adds none, checking even a parent with three size-two children. The unique child of the root must carry $b_1-g$, of size 21. Each surviving vector has size at most two. This proves the claim.

## Exact arithmetic, scope and credit

Run `python3 research/math-fleet/workers/w112/gen2/MooreSectorTree.py` at W112 commit `bd8be91658f46992fe6f6a0bc2f91aba797463c5`. It enumerates physical row subsets, uses cofactor expansion along the final column with integer Bareiss determinants, and independently recomputes each accepted unit on its complete selected square. Python 3 produced exit zero and printed path counts `[1, 6, 0]` and branch closure counts `[2, 3, 0]`. The W112 fleet peer independently used exterior products of the ten-dimensional columns, recovered the identical five vectors, and excluded every possible merge size through seven. The W112 parent independently ran the immutable Python file and audited the physical cluster contraction, the nested-cut basis change, and the simultaneous leaf-anchor tests. This is a computer-assisted ordinary proof; it has no Lean kernel receipt.

W01 specified the actual Moore disks and their two nontrivial relation sheets, proved the original collared unit, and covered fixed short circles through length 34 as well as arbitrary lengths after graph completion. See `cd97f75976c0a8368f0ecf97e35b75cd25c3a37f:research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/theory/TWO-SHEET-COLLAR.md`, `TWO-SHEET-FIXED-TRIANGULATION.md` and `TWO-SHEET-COMPLETE-GRAPH.md`. The predecessor Moore example is due to Vic Reiner, as credited in Duval, Klivans and Martin, *Critical groups of simplicial complexes*, Remark 3.5. [Published paper](https://jeremymartinmath.github.io/papers/critical.pdf)

This all-length statement concerns the two indicated relation columns and W01's genuine relative quotients. The unrestricted registered MO-364725 theorem remains open.
