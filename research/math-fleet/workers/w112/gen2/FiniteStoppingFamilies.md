# Seven-vertex binary stopping certificate

This smaller computation independently checks the only positive-dimensional seven-vertex parameter outside the upstream small-dimension and small-codimension bounds, n=3 and m=7. The earlier fleet mathematical result covers all inputs through nine vertices. This experiment supplies a smaller proof-search target. A kernel verification of its search tree remains pending.

For a nonempty missing-ridge family with complete lower skeleton, the integral pairing forces binary independence of its coface rows. Maximality forces stopping: no physical coface meets the family exactly once. An odd coface must meet it in exactly three of its four triangle facets, so all seven-vertex candidates are covered, up to relabelling, by requiring one fixed tetrahedron to contain its three fixed marked triangles.

The solver branches on a coface intersecting the currently selected rows once. One further member must be selected, and the alternate branches exclude earlier choices to partition the possibilities. A row already in the binary span of the chosen rows must be absent in any independent extension. Coefficients and Gaussian elimination use exact bits. Each terminal branch either has an isolated coface, has lost independence or supplies a witness. The run on seven vertices exhausted 12,042 nodes, with 6,180 closed leaves and no witness. The computation on eight vertices found an explicit independent stopping family of 34 triangles. Its existence concerns the binary conditions only.

[Reproducible search](finite_stopping_search.mjs) · [Exact run outputs](finite_stopping_results.json)
