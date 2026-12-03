# Locally compatible single-cycle probes with no common base coloring

For every \(k\ge3\) and \(m\ge2\), there is a triangle-free graph \(G\) of chromatic number \(k\) with \(m\) pairwise anticomplete marked five-cycles such that every proper subfamily of the \(m\) compressed single-cycle probes extends a common labeled \(k\)-coloring of \(G\), but the complete family does not. In particular every individual probe has chromatic number \(k\), and the amalgamation of all probes along their marked identity copies of \(G\) has chromatic number exactly \(k+1\). The common coloring is allowed to depend on the subfamily.

This proves that there is no bound, even for fixed \(k\), on the size of a minimally incompatible subfamily over unrestricted bases. With \(m=2\), the number of probes needed to force an increase is constant at every index. The large bases in the construction for \(k\ge4\) prevent an extremal order estimate.

## Three colors

Let \(R\) be the cycle \(x_0,a_1,x_1,a_2,\ldots,a_m,x_m,x_0\), of length \(2m+1\). For \(1\le i\le m\), take a new five-cycle \(D_i\) and join \(a_i\) by one edge to one distinguished vertex of \(D_i\). Call this whole graph \(L_m\). It is triangle-free and has chromatic number three, order \(7m+1\), and \(8m+1\) edges. Each cut edge separates a five-cycle from the other vertices.

In the single-cycle probe for \(D_i\), only \(a_i\) has neighbors on the mobile cycle. It is replaced by five independent representatives, one adjacent to each cycle vertex, each also adjacent to \(x_{i-1}\) and \(x_i\). The representative adjacent to the distinguished vertex is the marked original \(a_i\).

A proper three-coloring of the entire marked \(L_m\) extends to this probe precisely when \(x_{i-1}\) and \(x_i\) have the same color. If they have different colors, all five representatives are forced to take the remaining color, and one of their cycle neighbors has that color. If they have the same color, each new representative has at most two forbidden colors and can be colored independently. The original representative already has an admissible color.

To satisfy all equalities except the \(j\)-th, assign color 0 to \(x_0,\ldots,x_{j-1}\), color 1 to \(x_j,\ldots,x_m\), and color 2 to every \(a_i\). Give each five-cycle a proper three-coloring with its distinguished vertex different from 2. This respects \(x_0x_m\) and extends to every probe except possibly \(j\). Enforcing all equalities contradicts \(x_0x_m\). The complete amalgamation has order \(11m+1\). All extra representatives form an independent set, so a fourth color suffices. For \(m=2\) the orders are 15 and 23.

More generally, start with any finite triangle-free three-colorable graph \(R\) and a list of pairs \(s_i,t_i\) of distinct nonadjacent old vertices. Attach a private five-cycle and host \(a_i\) to each pair as above, with \(a_i\) adjacent to both vertices of the pair. The source has a proper three-coloring extending any three-coloring of \(R\), because each host avoids at most two prescribed colors and its pendant cycle can adapt. Its \(i\)-th probe enforces exactly the equality of the two old colors on the marked source. The subfamily indexed by \(J\) thus has a common extension exactly when \(R\) admits a three-coloring identifying all pairs in \(J\). This gives a direct representation of systems of equality constraints.

## Lifting to any number of colors

For \(k\ge4\), take a triangle-free graph \(F\) of order \(h(k+1)\) and chromatic number \(k+1\), trimmed of edges until it is edge-critical. For any one of its edges \(uv\), let \(E=F-uv\) with distinguished terminals \(u,v\). The terminals are nonadjacent and have no common neighbor. Every \(k\)-coloring of \(E\) gives the two terminals the same color, since otherwise the removed edge could be restored. A \(k\)-coloring exists by edge-criticality, and any prescribed common terminal color is realizable by permuting the palette. We use a fresh copy of \(E\) for each equality, with only its two terminals identified with prescribed vertices. This operation gives a triangle-free graph whenever the starting skeleton is triangle-free and the two identified vertices are distinct. A triangle containing an internal vertex of a gadget and vertices outside it would have to use both its terminals; they have no common neighbor inside the gadget. Triangles within the skeleton or a single gadget are excluded directly.

Let \(r=k-3\). Start with \(L_m\) and \(r\) independent color anchors \(p_1,\ldots,p_r\). For \(i<j\), add a private occurrence \(z_{ij}\) with the edge \(p_i z_{ij}\), and impose \(z_{ij}=p_j\) by a copy of \(E\). For every vertex \(v\) of \(L_m\) and \(1\le j\le r\), introduce a private blocker \(b_{vj}\) adjacent to \(v\), and impose \(b_{vj}=p_j\) by another copy of \(E\). Before attaching the equality gadgets, the new edges form stars and pendant edges, so the skeleton is triangle-free.

In every \(k\)-coloring, the anchor colors are pairwise distinct and the vertices of \(L_m\) must use the complementary three colors. Each \(D_i\) uses all three. Conversely any proper three-coloring of \(L_m\) extends to the whole graph \(G\) by choosing distinct anchor colors on the complementary palette, assigning blocker and occurrence colors, and extending each equality gadget. Hence \(\chi(G)=k\). Indeed a coloring with fewer colors, viewed from a \(k\)-color palette, would still have to display \(r\) distinct anchor colors and three further colors on any \(D_i\).

For the probe at \(D_i\), the patch hosts are precisely \(a_i\) and the \(5r\) private blockers for the vertices of \(D_i\). Each has exactly one cycle neighbor. The patch is independent, and the other vertices, including all blockers of \(a_i\), are fixed. A \(k\)-coloring extending a given marked coloring thus requires \(x_{i-1}\) and \(x_i\) to have the same color. Otherwise all representatives of \(a_i\) see the \(r\) distinct forbidden colors on its fixed blockers and two different colors on its chain neighbors. This forces the one remaining color on all five representatives, contradicted by one cycle vertex.

Conversely, if the chain-neighbor colors agree, color each new cycle-blocker representative with its original anchor color. It keeps all its noncycle neighbors and sees one cycle vertex, whose color belongs to the complementary three. Color each new representative of \(a_i\) with one of those three colors, avoiding its common chain-neighbor color and its single cycle-neighbor color. There are no edges between moving representatives, and the marked original labels can be kept. This proves the identical equality criterion for the larger palette. The same cut coloring as before, extended through the equality gadgets, works for every proper subfamily. The edge \(x_0x_m\) rules out a common coloring for all probes. One new color on all newly added representatives suffices for the upper bound \(k+1\).

For clarity, the order of the base just constructed is

\[
 |G|=7m+1+r+
   \left[\binom r2+r(7m+1)\right](h(k+1)-1).
\]

Every equality uses one new occurrence or blocker and \(h(k+1)-2\) internal gadget vertices. Each single probe adds \(4(1+5r)\) vertices. The full marked amalgamation therefore adds \(4m(1+5r)\) vertices. For \(k\ge4\) the source already contains a copy of \(E\) on \(h(k+1)\) vertices. The result proves the joint consistency mechanism at every chromatic index on unrestricted bases, without constructing any near-minimum base.
