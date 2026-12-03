# Two simultaneous cycles can defeat a common coloring of both separate tests

Two anticomplete induced five-cycles and just two exterior vertices suffice to distinguish simultaneous compression from any family of the corresponding two single-cycle tests. The same labeled three-coloring extends to each separate compressed test. Simultaneous compression has chromatic number four, already when the cycles are allowed to move independently without interchanging them. Every additional patch edge in this independent-motion example comes from an actual twisted copy. The obstruction arises from the required agreement of colors on representatives identified across copies.

## Construction on twelve vertices

Take two disjoint cycles \(X=(x_0,\ldots,x_4)\), \(Y=(y_0,\ldots,y_4)\). Add the path \(x_0,u,v,y_0\), with no further edges. Color each cycle \(0,1,0,1,2\) in the displayed order. Give \(u\) color 1 and \(v\) color 2. These choices fix the marked copy of the whole base in every test.

In the single \(X\) test the five representatives \(u_i\) see \(x_i\) and the unchanged \(v\). Give each a color from \(\{0,1\}\) different from that of \(x_i\), taking \(u_0=1\). All other base vertices keep their colors. In the single \(Y\) test take \(v_j\in\{0,2\}\) different from the color of \(y_j\), with \(v_0=2\). Thus even gluing these two tests on their entire marked base has a three-coloring.

Under independent simultaneous motions, the five \(u_i\) see \(x_i\), and the five \(v_j\) see \(y_j\). All \(25\) cross edges \(u_i v_j\) are present. Rotations on the two cycles can send \(x_0,y_0\) to any prescribed \(x_i,y_j\) at once. In a three-coloring each cycle uses all three colors. Its five neighboring representatives therefore cannot be monochromatic. The two complete-to-each-other families would use disjoint color sets of sizes at least two each, which is impossible. Four colors suffice by reserving \(\{0,1\}\) for the \(u\) family and \(\{2,3\}\) for the \(v\) family. Each representative avoids its one cycle neighbor. With interchange each family gains five representatives on the other cycle. The four-color construction still applies and the 20-vertex independent-motion graph is still present.

The ordinary, uncompressed union of all twisted copies also admits a three-coloring. Start with any proper three-coloring of the two cycles. In each copy the private path vertices \(u,v\) each have at least two available colors after their respective cycle contact. Choose distinct colors for them. The copies make these choices independently. Thus the example distinguishes the two chromatic tests even when all uncompressed twists are present.

| Test | Order | Edges | Chromatic number |
|---|---:|---:|---:|
| Move \(X\) only | 16 | 21 | 3 |
| Move \(Y\) only | 16 | 21 | 3 |
| Move both independently | 20 | 45 | 4 |
| Move both and allow interchange | 30 | 120 | 4 |

The standard-library replay constructs the groups' images and all target edges, checks triangle-freeness and the marked induced base, verifies a coloring on each edge, and checks the complete \(5\)-by-\(5\) subgraph between the indicated families. It also counts which patch edges actually arise together in a single twist. The independent-motion target has no patch edge outside those images. The full interchange target has 40 additional such edges. Run \(\texttt{python math_resume_round3/critical/verify_two_cycle_separation.py}\). The returned checks are in TWO_CYCLE_REPLAY.json.

## An exact three-color criterion for any number of cycles at least two

Let \(D\) be the union of \(r\ge2\) pairwise anticomplete induced five-cycles in a finite triangle-free graph \(G\). Use the full group allowing independent dihedral actions and all permutations of cycles. Each exterior host \(v\) has \(L(v)=|N(v)\cap D|\). On each cycle its contact is empty, a singleton, or a nonadjacent pair. For each image \(I\) of its contact under the full group use a representative \(v_I\) adjacent to \(I\). For \(L(v)=0\) this is just the original fixed vertex. Two exterior representatives \(u_I,v_J\) are adjacent exactly when their hosts are adjacent in \(G\) and \(I\cap J=\varnothing\). The fixed neighbors of adjacent hosts are automatically disjoint by triangle-freeness of \(G\).

The compression has chromatic number exactly three if and only if the following hold.

1. Every exterior host satisfies \(L(v)\le2\).
2. Every edge \(uv\) outside \(D\) satisfies \(L(u)+L(v)\le1\).
3. The graph on the fixed hosts \(L=0\) has a proper three-coloring for which the fixed neighbors of each \(L=1\) host use at most one color.

For necessity, assume a three-coloring of the whole compression. Each cycle has two colors occurring twice and the third once. Up to names and dihedral symmetry, it reads \(0,1,0,1,2\). This pattern has a nonadjacent pair realizing any prescribed two distinct colors. Moreover it has a singleton, and a nonadjacent pair, whose removal leaves all three colors on the cycle. For the displayed pattern one can remove position 0, or positions 0 and 3, respectively.

If \(L(v)\ge3\), the host either touches at least three cycles or has a two-point contact and a nonempty contact on distinct cycles. In the first case move contacts on three cycles to see three prescribed distinct colors. In the second place a nonadjacent pair on two colors and a point of the other contact on the third. Some representative then sees every color. This proves condition 1.

For condition 2, first consider a host \(v\) with one point on each of two cycles and any exterior neighbor \(u\). Choose a representative \(u_I\) whose removal of contact vertices \(I\) leaves all three colors on each cycle. Such an image exists by the pattern observation and independent motions, since \(L(u)\le2\). Given any proposed color \(a\) for \(u_I\), choose a \(v_J\) whose two contacts see the other two colors and avoid \(I\). This is possible on its two distinct cycles. The representative \(v_J\) must be colored \(a\), but the disjointness of \(I,J\) makes it adjacent to \(u_I\). Thus a host of this form has no exterior neighbor.

It remains to consider edges whose positive endpoints have all their contact on one cycle. If both endpoints have positive contact, allow all representatives of one host placed on \(X\) and all representatives of the other placed on a different cycle \(Y\). This is where the full permutation action is used. Each family collectively sees its entire cycle and hence cannot be monochromatic. The families are complete to each other because their footprints are disjoint, contradicting a palette of three. If the edge joins a zero-contact host and a host with a two-point contact on one cycle, its five placements on that cycle are the independent shadows of \(M(C_5)\), with the fixed neighbor as their apex. This also excludes three colors. These cases give condition 2.

For condition 3, all representatives of a one-point host see the same fixed neighbors. If those neighbors use two colors, only the third could cover all the representatives. Some representative sees a cycle vertex of that third color. Three colors on the fixed neighbors already prevent any extension.

Conversely color \(D\) by any proper three-colorings and color the fixed hosts as in condition 3. By condition 2 every representative of a two-point host has only its two cycle neighbors, so takes any missing color. Each representative of a one-point host sees its one cycle color and at most one fixed-neighbor color. It can take a free color, and no two positive hosts are adjacent. This completes the coloring.

## Consequences with a larger palette

Let \(G\) have chromatic number \(k\ge3\) and take any coloring of \(G-D\) with a palette of \(k-1\) colors. Vertex-criticality supplies such a coloring on a minimum base. Suppose some two color classes contain no host of load at least three, and there is no edge between them whose endpoint loads sum to at least two. The graph of hosts in those classes is bipartite, so its two side colors give condition 3 for its fixed hosts. Apply the three-color criterion to those two classes and \(D\), reserving their two colors and one fresh color. All representatives of the remaining hosts retain their host color. This gives a \(k\)-coloring of the entire compression.

In particular, write \(s\) for the number of colors used by hosts with \(L\ge3\) in the chosen coloring. If the lift requires more than \(k\) colors, then for every pair among the \(k-1-s\) other colors at least one host edge with load sum at least two joins those classes. At least \(\binom{k-1-s}{2}\) such edges are necessary in the induced subgraph on those colors. This applies for each choice of the \((k-1)\)-coloring. No sufficiency of that edge count is asserted.

There is a separate sufficient condition for a positive lift with any \(k\). Fix a \(k\)-palette proper coloring \(c\) of \(D\) and the fixed \(L=0\) subgraph. For any host \(u\) of positive load, let \(P_u\) consist of the colors absent on its fixed neighbors. Consider an edge \(uv\) between positive hosts, each having its contact wholly on one cycle. If two distinct cycles \(X,Y\) satisfy
\[
 P_u\subseteq c(X),\qquad P_v\subseteq c(Y),\qquad |P_u\cup P_v|\le3,
\]
then \(c\) cannot extend. The \(u\) representatives placed on \(X\) are collectively adjacent to every vertex of \(X\) and can only use colors from \(P_u\). A monochromatic assignment would conflict with one of their cycle neighbors. They need at least two colors. The analogous \(v\) family on \(Y\) also needs two. The two families are complete to each other and their union palette has size at most three. If some such edge and cycles exist for every coloring \(c\) of the fixed core and cycles, the compressed graph requires at least \(k+1\) colors. The twelve-vertex example realizes this condition with \(k=3\).

The session contains an all-index sublinear order bound for appropriately chosen moving cycles. These arguments isolate a possible local chromatic obstruction and produce an exact finite separation. They give no uniform instance on minimum witnesses, so R2.H2 remains open.
