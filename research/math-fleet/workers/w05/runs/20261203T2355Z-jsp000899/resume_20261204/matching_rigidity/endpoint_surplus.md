# Extra distances among diameter endpoints with different midpoints

Suppose $k\ge2$ pairwise disjoint diameter segments are precisely the diameters of their endpoint set. Assume that their midpoints are not all the same. Write $d=k+e$ for the number of distinct positive distances among the $2k$ endpoints, $C=\max(1,32e)$, and $L=2\lceil\exp(3\cdot24^{12})\rceil+20$. Then
\[
                 k\le 2e+2+C+L(2C)(2C-1).
\]
In particular these endpoints force $k+\Omega(\sqrt{k})$ distinct distances, without any hypothesis on extra points in the ambient set. This conclusion applies to any matching diameter graph after discarding isolated vertices. If the endpoints are concyclic, one has the stronger
\[
                          d\ge \left\lceil(3k-1)/2\right\rceil .
\]
The cyclic bound is exact for every odd $k\ge3$.

## Cyclic case

Let $A$ be the $2k$ endpoint angles. Were $d<(3k-1)/2$, their difference set would have size at most $2d+1<3k$. The elementary small-doubling argument in [the one-spare-distance proof](near_saturation.md) shows that $A$ is contained in an equally spaced grid of some order $m=|A-A|$ with $2k\le m<3k$. The angles occupy more than half the grid, so every step occurs and their diameter is the maximum grid chord. An even grid makes this an antipodal matching, contradicting the midpoint hypothesis. In an odd grid the longest chords form a cycle. The $2k$ selected vertices induce $k$ disjoint edges in that cycle, which requires at least $k$ deleted vertices to separate the $k$ edge components. This contradicts $m<3k$. When $m=2k$ is itself even there are no deletions but the even-grid argument already applies.

For sharpness take an odd $k\ge3$. The maximum chords of a regular $3k$-gon form a cycle because their step $(3k-1)/2$ is coprime to $3k$. Keep two successive vertices out of each three in that cycle. The maximum-chord graph on the selected $2k$ vertices is a matching of size $k$. Its chords have different midpoints: a positive-length non-diameter chord is determined by its midpoint on a fixed circle, since its supporting line is the perpendicular through that midpoint to the corresponding radial line. More than half the grid is selected, so all $(3k-1)/2$ different grid lengths occur. In particular these examples have no collinear triples.

## Noncyclic case

Use the [elementary rotation theorem and the orbit palette count](arbitrary_slack.md). The rotation theorem covers all $2k$ endpoints by at most $C$ samples of orbits of one rotation; there are no extra sites to cover. At least $2k-1$ endpoints are noncentral. If they lay on a single positive-radius circle and the center were not an endpoint, the endpoint set would be cyclic. If the center were an endpoint, its matched diameter would have length equal to that circle's radius, and every other endpoint would be a diameter neighbor of the center, violating the matching assumption. Thus at least two positive radii are occupied.

Choose one pin in each layer for internal spokes and one pin in a least-populated layer for spokes to every other layer. The union bound already proved for those palettes gives
\[
 2d\ge \tfrac32(2k-1)-C-L(2C)(2C-1).
\]
With $d=k+e$ this implies the stated inequality. In the cyclic case $k\le 2e+1$ already suffices. The absolute constant in the noncyclic assertion comes from the published unit-equation bound applied at rank two; the polynomial dependence on $e$ comes from the geometric number of orbit samples. No assertion of sharp asymptotic order for arbitrary endpoints is made.
