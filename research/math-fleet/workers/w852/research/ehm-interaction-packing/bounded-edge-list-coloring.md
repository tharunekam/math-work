# Bounded edge list coloring

Any graph whose edges are covered in one direction by sets of at most κ vertices has a proper coloring with any palette of cardinality greater than κ, for κ infinite. A maximal partial coloring has forward-closed domain. At an omitted point take a forward-closed set of size at most κ and assign its new vertices distinct colors avoiding all old colors in that set. The two closure conditions ensure every old edge incident to a newly colored vertex has its old endpoint in that same set.

The standalone auxiliary check on Lean 4.36.0 returned three standard axiom reports and zero errors or warnings. This is a combinatorial ingredient of the graph projection result. The full pinned Lean 4.33.1 workflow is separate.
