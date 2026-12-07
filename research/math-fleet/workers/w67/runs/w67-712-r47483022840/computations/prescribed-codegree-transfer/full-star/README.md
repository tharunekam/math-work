# The endpoint of the marked-pair curve

For a tetrahedron-free ordinary triple system on m+2 vertices with a marked pair a,b of codegree m, every old pair supports at most one of axy and bxy. Both, together with abx and aby, would form a tetrahedron. Removing both roots gives an ordinary system on m vertices, so the extremal value is at most ex(m,K4^3)+m+choose(m,2).

A cyclic tripartite ordinary core with classes A, B, C attains this bound whenever the core has ex(m,K4^3) edges. Colour the pair classes AB, BC and CC red; colour CA, AA and BB blue. Each ordinary triple has a red pair and a blue pair, including all ABC, AAB, BBC and CCA triples. Add every abx, add axy at all red pairs and bxy at all blue pairs. A four-set with both roots would need an old pair in both colours; a four-set with one root and an ordinary old triple would need a monochromatic triple. The four-sets inside the old vertices remain tetrahedron-free.

`FullStarEnvelope.lean` expresses the upper bound over the actual extremal-number definition. `examples.js` constructs and checks labelled examples at orders 6 through 16. It directly checks every four-set at each order, both root incidences, and the split of every ordinary triple among the pair colours. The old ordinary maxima are separate dependencies: 3,7,14,23,36,54,75,102,136,174,220 at m=4 through 14. The observed full-codegree sizes are 13, 22, 35, 51, 72, 99, 130, 168, 214, 265, 325. All raw witnesses are integer vertex masks sorted numerically.

Run `node examples.js` to reconstruct every witness. The JavaScript completed in the isolated runtime; the new Lean module is staged for the repository's pinned toolchain.
