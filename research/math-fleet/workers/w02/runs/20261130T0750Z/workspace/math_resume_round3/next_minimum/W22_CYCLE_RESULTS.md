# Five-cycle compression in the specified 22-vertex minimum graph

The supplied 22-vertex, 70-edge five-chromatic witness has **600 induced five-cycles**. None of its 42,542 vertex-disjoint pairs is anticomplete. Every single-cycle compression has **chromatic number exactly five**. These conclusions concern this labeled witness.

The enumeration checked all 26,334 five-vertex subsets. Five vertices induce a five-cycle precisely when all five induced degrees are two. A simple graph with that degree sequence is a union of cycles of length at least three, so on five vertices it must be one cycle. The census then examined all 179,700 unordered pairs of distinct cycles. Of the disjoint pairs, 124 have three cross edges, the minimum. An independent enumeration by chordless walks and a search outside each cycle's closed neighborhood agreed on the 600 cycles, the number of disjoint pairs, and the absence of an anticomplete pair. Thus no eligible pair occurs here for the simultaneous two-anticomplete-cycle construction.

For every individual cycle, the marked 22-vertex graph embeds in the compressed graph, giving the lower bound of five. The certificate file gives a proper five-coloring of every target. An independent verifier rebuilt the cycle orbits and checked every one of the 399,422 target edges across the 600 graphs. Their orders were 70, 74, 78, 82, 86, and 90, with multiplicities 6, 42, 93, 175, 206, and 78, respectively.

The particular five-coloring provided with the source extends on exactly 267 of the cycles. Different colorings serve on the other 333. For 197 of these 333, one new vertex sees all five prescribed colors immediately. For 134 more, successively assigning the unique remaining color at forced vertices produces an empty list. For the last two, exhaustive branching on an available list followed by the same reasoning needs just one and six branch points. This establishes precisely what happens to the supplied coloring. Whether a different single base coloring works across every probe is a separate question.

The witness SHA-256 is 2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b. The certificate search capped the supplied-coloring search at 32,000 nodes or 50 milliseconds per case, the unrestricted search at 90,000 nodes or 125 milliseconds per case, and the total run at 165 seconds. Every case produced a witness within its budget.

The following commands replay the census, positive colorings, and supplied-coloring refutations from this directory.

    python -B enumerate_w22_pentagons.py
    python -B independent/verify_w22_pair_eligibility.py
    python -B color_w22_pentagons.py --verify
    python -B independent/review_w22_single_certificates.py
    python -B verify_w22_marked_failures.py
