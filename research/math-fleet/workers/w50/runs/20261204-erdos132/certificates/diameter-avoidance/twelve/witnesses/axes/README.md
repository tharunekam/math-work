# A circle reduces the two exceptional observer banks to 183 cases

Let the vertices lie on one circle centered at O. For a noncentral observer z, two boundary vertices a,b have equal squared distances to z exactly when the vector b−a is perpendicular to z−O. Consequently, once one pair of distinct boundary vertices has equal observed radii, every other boundary pair has equal radii exactly when its chord is parallel to that first chord. A repeated pair exists by the pigeonhole principle. The hexagon has six boundary sites using at most four non-unit labels. The heptagon has seven boundary sites using at most five labels.

For the centered hexagon the center is already in the core, so any additional observer is noncentral. For the heptagon the branch under consideration has at least four distinct spoke labels, whereas a central observer has one. Thus the necessary condition applies in both cases. The hexagon center's own spoke remains unrestricted.

For chord endpoints i,j,k,l with squared-distance table Q, parallelism is equivalent to

    (Q(i,l)+Q(j,k)−Q(i,k)−Q(j,l))² = 4 Q(i,j) Q(k,l).

This is the two-dimensional Gram determinant identity. The archived masks evaluate the equality directly in the normalized rational hexagon and irreducible cubic heptagon fields. The test is independent of the real embedding. It requires no trigonometric approximations.

The hexagon has 2,187 inactive words, 13,675 words rejected by a pair of chords, and 522 words with a possible equality pattern. The latter are exactly 87 of the archived symmetry representatives. The heptagon has 27,725 inactive words, 49,728 chord rejections, and 672 possible patterns, corresponding to 96 representatives. Each of the 183 representatives carries a direct integral relation in axis-certificates.jsonl using the thirteen physical rows.

Run `python circular_hints.py ../CappedStarBank.lean sparse-star-certificates.jsonl regenerated` from the parent witnesses directory. The program builds every chord mask, checks each symmetry on the exact chord table, and independently decodes a witness for each of the 94,509 input words. Each word receives an inactivity flag, an explicitly contradicted pair of chords, or an exact dihedral relabelling of a retained representative.
