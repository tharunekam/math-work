# Injective heavy colors and pair forests

In the sparse mixed-rank residual, there are at most n supports of size at
least three. Give those supports distinct colors from the n-color palette.
For a two-element support uv, let L(uv) omit the heavy colors used at u or v.
Linearity implies two distinct points v,w have at most one heavy color in
common: the color labels one heavy support, and two different supports cannot
both contain v and w.

For two edges uv,uw of the same star, the union of their lists consequently
misses at most b(u)+1 colors, where b(u) counts the heavy supports through u.
Counting the points on all the lines through u gives 2b(u)+d(u)≤n−1, where
d(u) is the degree in the pair graph. Thus the union has at least d(u)
colors, even when a single list is shorter than d(u).

Orient a forest away from its roots. Remove all outgoing edges of a vertex
of greatest level among those still having children. Their opposite
endpoints are leaves in the remaining graph, and at most one already
colored edge enters the chosen vertex. To restore the deleted star,
remove the color of that incoming edge from the candidate lists. Every
single list had at least two colors, and the union of any two had at
least d(u). Every subset now has at least as many colors as edges.
Hall's theorem chooses distinct colors for the entire star. No degree
bound is required. The orientations in the Lean statement specify a
parent and a child for each edge, increasing levels, and at most one
edge entering a vertex.

The same geometric observation suggests an extension to cactus graphs
built from bridge and cycle blocks. A new vertex has at most two
incoming edge colors when its child blocks are processed. Color all
outgoing attachment edges at that vertex simultaneously by Hall. A
singleton remaining list has room after two exclusions when the vertex
has an additional edge. All interior cycle edges have endpoint degrees
at least two and hence have at least three list colors. Fill each
remaining path, avoiding at most two previously used colors at any step.
The cactus block decomposition and its composition are additional formal
obligations beyond the forest result.

The separate ten-point grid example shows why unrestricted proper
precoloring of large supports cannot replace injectivity here.

The pair-union estimate also applies when a properly list-colored core
is already present. In particular, if the 2-core has maximum degree at
most three, color it by the registered subcubic list theorem using the
original lists. The parts outside the 2-core are trees. At a core vertex
with k≥1 outgoing tree edges and p≤3 colored core edges, each outgoing
list has more than p colors: for an outgoing edge uv the incidence bound
gives 2|L(uv)|≥d(u)+d(v)+2≥p+k+3>2p. Hall assigns its outgoing colors
simultaneously. Off the core only one parent edge is precolored. This
argument on paper permits nonbipartite subcubic cores and unbounded
degrees in the full pair graph. Its Lean bridge needs a 2-core
decomposition and an extension preserving colors on that core.
