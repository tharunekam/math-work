# Twelve sites with a distance on at most three pairs

Let A be a twelve-site planar set with six realized distances. Choose a distance which occurs on one, two or three unordered pairs. Regard those pairs as a simple graph H on its incident sites. The common core consists of all sites outside H. It has at least six points. For every maximal independent set I of H, the core together with I uses at most the other five distances. Its size is nine, ten or eleven. The finite result below assumes physical coverage by the existing five-colour catalogues at those sizes.

## A repeated profile is geometrically impossible

Distinct exterior sites with identical distance labels to the core would place the entire core on their perpendicular bisector. Seven distinct collinear sites realize at least six lengths by counting from an extreme. For a six-site core use the following stronger observation.

No planar set using at most five distances can contain six collinear sites and a seventh distinct site. Let the collinear sites in order be x0 to x5. Each extreme realizes five different lengths to the remaining five, so either extreme realizes the whole palette. Let delta denote its smallest length. The pairs (x0,x1) and (x4,x5) both have length delta. Any two unequal lengths in the palette differ by at least delta, since each is measured from x0 and their difference is a distance between two of the collinear sites. If the seventh point is outside the line, strict triangle inequality shows that its two distances to each delta pair differ by less than delta. They must therefore be equal. The two perpendicular bisectors are parallel and distinct. If the seventh point belongs to the line, the new set already has at least six lengths.

The six-site core in the three-edge matching belongs to a nine-site five-colour set by adjoining three independent endpoints. The observation applies there. Thus every assigned exterior profile is distinct, including in the six-site-core case.

## Exhaustive finite calculation

Each common core is canonically labelled over all site permutations and all colour relabellings. The verifier records every frame attaining the smallest word and all permutations of any unused hues. Each five-colour card is restricted to the core in all possible ways. Its exterior profiles and all their internal edge colours form the allowed assignments on a maximal independent set of H. Every pair of endpoints outside H is represented in such a set. Joining assignments agreeing on their shared variables therefore includes every possible physical configuration. The pairs of H receive the sixth colour. The cardinality check sums all 66 unordered edges.

The input has 57 original nine-site models, 19 original ten-site models, and four eleven-site models up to permutations of sites and hues, obtained from all 123 anchored eleven-site presentations. With three edges there are precisely five nonisomorphic graphs without isolated vertices: triangle, star, path, disjoint union of a two-edge path and one edge, and a three-edge matching. Their respective numbers of complete labelled assignments are 480, 4,392, 3,850, 32,248 and 222,960. Each assignment has at least three rare lengths. The corresponding one-edge and two-edge checks agree with the independently written four-anchor gluings.

In the three-edge matching, allowing repeated profiles on a six-site core with the consecutive-point line pattern would leave 288 labelled two-rare assignments. The geometric observation above removes every one. Reported counts retain the given endpoint labels and common-core normalization. They are exhaustive upper lists, not counts of Euclidean isometry classes.

Given physical five-colour catalogue coverage, any remaining twelve-site six-colour counterexample to three rare distances has smallest multiplicity at least four. The counting computation and geometric argument are distinct from a complete stock-checked unconditional theorem. The input word and anchor data are immutable at 5154b596c92122ffe6660c25c5e2170ab02bf518 and df0f4e7828def32bc46b2cc6444ed570bd889cfe.
