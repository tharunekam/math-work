# Two intersecting opposite pairs force rank seven

In the regular weight-twelve-pivot case with histogram (8,3,22,4), the six double-maximum hosts cannot span dimension six if exactly two opposite pairs meet in marked rays.

Two independent kernel calculations first recovered identical physical images on all 211 admissible signed assignments. The canonical form census considers both the six- and seven-dimensional images in the same eight-dimensional source. Comparing the actual kernel rays after inverting each source transformation gives exactly 136 rank-six kernels and 2,218 rank-seven kernels. The equality of complete lists is checked by `compare-eight-kernels.py`.

All 136 six-dimensional configurations exclude an internal pivot by the original-coordinate cap and compulsory maximum-to-positive secants. Their common six-flat K therefore contains exactly four weight-three marks and 19 positive marks altogether, by the weight and saturation equations in RANK-SIX-THREE-INTERSECTIONS.md. These equations depend only on the four maxima, eight lights, three weight-two marks, and six known double hosts in K.

Enumerating the remaining K points produces 121,224 cap and compulsory-secant compatible sections. The 364 hyperplane-lift inequalities leave 21,498. Only 34 can supply the requisite distinct partners in K for the four heavy marks. They occur in eight geometric roots, all in layout 21, and admit 148 possible exact heavy-partner graphs. Every additional heavy mark beyond the six original double hosts has five distinct K partners on its high-free planes. It therefore sees all eighteen exterior marks and imposes another perfect matching, alongside those of the four maxima.

The full affine enumeration for the 148 graphs considered 2,531,700 original-coordinate plane options. All 40,240 first choices closed, in 5,548,001 nodes and 3,247,985 terminal contradictions. The largest search used 56,550 nodes against the 2,000,000 node limit. The row-by-row outcomes and complete two-stage section inputs are supplied. At rank seven, 2,218 physical cores still pass the initial tests for this intersection type.

As an independent relaxation for the earlier three-intersection rank-six proof, using only the 36 maximum-matching lines on its 20 remaining sections also yields no affine matchings. All 7,440 first choices closed in 12,920,652 nodes. This second exhaustion allows the actual five lower partner lines at each extra heavy to remain unassigned, and uses only the previously deduced fact that each extra heavy meets all 18 exterior points.

## Reproduction

Run `replay-two-intersections.sh` after the basic core-roster script. Its geometric enumeration writes both complete section censuses and the complete list of inputs to the finite affine searches. The verifier checks the complete index boundary, all terminal flags and the maximum node count for all 148 roots.
