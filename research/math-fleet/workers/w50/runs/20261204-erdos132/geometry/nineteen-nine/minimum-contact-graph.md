# Minimum-contact graph reduction

An exhaustive graph audit on three through six vertices reduces the bound of at most 2n−3 equal-length edges to three geometric exclusions. Two distinct planar circles have at most two common points. Four distinct planar points cannot be pairwise equidistant. Five distinct points at the same distance from a center cannot form a cycle of that same edge length.

The audit classified all 4,944 six-vertex graphs having at least ten edges. Of these, 4,872 have three common neighbors for some pair and 72 contain a five-wheel. The 56 five-vertex graphs having at least eight edges all have three common neighbors for some pair. The sole four-vertex graph above five edges is the complete graph.

For the five-wheel exclusion, translate the center to the origin. Three successive unit-circle contacts u,v,w satisfy w=v−u, using the two intersections of the circles centered at 0 and v. A distinct five-cycle would therefore have vertices u,v,v−u,−u,−v. Its closing edge requires the squared norm of u+v to equal the squared radius. The first edge and the two radii require it to equal three times that radius, which is positive.

This argument applies to arbitrary equal-length graphs on distinct planar points. For a disconnected seven-vertex graph, every component has at most six vertices. The component edge bounds yield at most nine edges, including isolated vertices. Consequently the H5 minimum-distance graph with at least eleven edges is connected.

The JavaScript enumeration is a reproducible combinatorial audit. Kernel-checked finite coverage and the geometric Lean interfaces are under construction. This record does not claim native Lean acceptance.
