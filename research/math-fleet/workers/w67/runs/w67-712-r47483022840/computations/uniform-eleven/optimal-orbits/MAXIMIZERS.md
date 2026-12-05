# Classification of the eleven-colour maximizers

There are **1,395 isomorphism classes** of templates attaining $732/1331$ at uniform weights. On an eleven-element labelled colour set there are **27,354,615,750** such templates.

The only ordinary skeletons capable of attaining this score are the 40 classes with 102 ordinary triples. Each requires exactly 40 directed arcs. Across the chosen labelled representative of every skeleton, there are 7,896 distinct maximizing assignments. The number 7,896 sums 40 counts taken with each ordinary skeleton held fixed.

For every skeleton, the generator enumerates every admissible outgoing set at every source, including sets that are not maximal. It uses independent-set upper bounds and disjoint forced antiparallel pairs only for pruning. The full automorphism group of the ordinary skeleton acts on the resulting assignments. Each saved orientation is lexicographically least among the eleven-component integer outgoing vectors in its orbit. The files record the ordinary automorphism order, the orientation stabilizer and the resulting orbit size.

For the orbit with directional stabilizer $s$, the fully labelled contribution is $11!/s$. The verifier checks both the ordinary and directional stabilizer equations. It directly expands each recorded orbit, checks the ordinary and directed constraints, and performs a separate fixed-source-order enumeration of *all* feasible 40-arc assignments. Every one of the 7,896 assignments is matched exactly once to a published orbit. The independently traversed fixed-order search has 485,347 states. The generator traversed 501,933 states using dynamic source order.

## Files and reproduction

The 40 files `ordinary-00.json` through `ordinary-39.json` under `maximizers/` contain all 1,395 representatives. Their ordinary masks use colex triple bits, and their outgoing vectors use bit $j$ for target colour $j$. The generating and checking programs use Node.js built-ins only.

~~~sh
node classify-maxima.cjs order11.json.gz > all-maxima.json
node check-maxima.cjs maximizers
~~~

The first command returns one object with a `families` array. Its forty entries are the individually stored files. The second command verifies the stored files directly and reproduces `maximizer-orbits-replayed.json`.
