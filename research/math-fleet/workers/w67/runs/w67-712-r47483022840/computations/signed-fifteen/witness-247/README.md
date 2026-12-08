# An explicit fifteen-point signed value 247

The rows in `witness.json` are fifteen zero-based outgoing vertex masks. Each hole is a three-vertex mask. Every triple that contains neither a directed fork nor a designated hole is ordinary. Verify all 455 triples and 1,365 four-point sets with `node -p "require('./verify.cjs')(require('./witness.json'))"`. The template has 268 ordinary edges, 78 arcs, and 21 holes, giving signed score 247. This is an attained lower bound.
