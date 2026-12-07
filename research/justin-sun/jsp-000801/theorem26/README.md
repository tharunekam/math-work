# Download the complete classification and extension proof

The [frozen source and proof archive](Erdos963-Positive26.tar.gz) has SHA-256
`be06a30fd2f3f503e0492cf80cbfd3323b0ee72f5f487c43bbde93f6edc8b3d2`.
The manifest and relative replay paths below apply inside its extracted
`Erdos963-Positive26` directory. The full [proof](PROOF.md) and
[independent review](REVIEW.md) are readable here without extraction.
The fresh archive replay completed successfully; its receipt and eleven stage
logs are in `replay-full`.

# Thirteen-positive uniqueness and a mixed dimension-five bound

**Every thirteen-point positive integer set with dissociated dimension at most four is a positive integer multiple of BAKKAOUI's set {1,2,3,4,5,6,7,8,9,10,12,13,15}.** The classification and a separate finite graph coloring prove that every 27 positive reals, and hence every 54 arbitrary distinct reals, contain a dissociated six. The latter implication uses the separately frozen sharp result that fourteen is the largest cardinality of a positive odd set of dimension at most five.

The complete analytic coverage, the meaning of each certificate, and the arithmetic reduction to forty exceptional ratios appear in [the proof](theory/extremal4/README.md). The first classification uses a 99-cone cover of the possible largest odd part and tests 279 local parameter loci. The second uses a 147-cone cover, admissibility tests for each possible even value independently, and all required intersections of their loci. It checks 1,251 complete choices over 224 intersections and has the same sole solution. Both traversals exclude all positive-dimensional families. The [separate mathematical review and fresh replay](review/EXTREMAL13_REVIEW.md) check the fixed sources and resulting classifications. The graph computation is provided both as an exact clique search and as 41 complete proper colorings with at most twelve colors. A third program derives every graph edge from the 301 relevant quartet subset-sum tables and checks the supplied colorings independently.

Every phase specific to the classification and coloring uses Python standard-library arbitrary-precision arithmetic. Reproduce the unique extremizer, graph bound and the small-dimensional premises with

    python replay.py --out /tmp/unique-thirteen-checked

For the full real dimension-five corollary, the sharp fifteen-odd dependency is Erdos963-Odd15.tar.gz with SHA-256 2e4961eacca5ab7690393b5993a464e3b62adccbe387eafe0a8ea9b1c6f8b501. That separate archive uses NumPy and C++20 in addition to Python. The driver can replay the dependency as well after verifying the hash.

    python replay.py --out /tmp/mixed-twenty-six-checked --odd15-archive /path/to/Erdos963-Odd15.tar.gz

The optimal positive dimension-five cardinality remains between 24 and 26 inclusive on the basis of these results. The unrestricted conjecture covers every dimension. This proof concerns the stated finite extremal problems.
