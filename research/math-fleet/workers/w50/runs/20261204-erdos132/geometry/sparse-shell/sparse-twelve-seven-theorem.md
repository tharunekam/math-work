# Every sparse seven-distance set has at most eleven points

**Theorem.** Every twelve distinct planar points with at most seven interpoint distances contain four collinear points, five concyclic points, or two different three-point arithmetic progressions. An arithmetic progression is an unordered three-site subset with a midpoint. Two intersecting progressions count. The theorem has no frequency or degree hypotheses.

## Configurations with an eight-site six-distance subset

Choose one such eight-site subset. Its labeled word occurs in the published L8 tables in the seven-distances subdirectory of alonamit1729/planar-distance-sets, revision 78a847bf10c6e12b12b89091d19947b1f828e500. Testing the finite fields and moving charts is the reduction already given verbatim for thirteen sites in sparse-thirteen-seven-theorem.md; request four added sites rather than five. The three quadratic four-old exceptions still have zero possible non-field observers after the exact two-circle test.

For all 1,567 rigid field orbits, 1,162 already violate sparsity on the eight pins. The other 405 yield 11,276 compatible labeled twelve-site sets: 11,242 have two progressions, 5 more have four collinear, and the other 29 have five concyclic. See twelve-seven-rigid-anchors.md at 9d777e37918535dc2d142310f6086fd7bfc20ada.

Four moving charts identically violate sparsity, and the other ten have no generically compatible four-observer selection. All exceptional parameters were generated from the original fourteen.special_values logic with need=4, with its universal-case branch examined explicitly. In particular the optional eighteen-site child-family pass in variable-twelve-seven.py was never needed. On 2,476 real-root factors there are 2,392 physical solution records, including missed rational parameter points. Exact saturation yields 435 compatible sparse-pin twelve-site selections; 430 have two progressions and 5 have five concyclic points. See twelve-seven-all-moving.json at 6ad5db6eefcb153906146ac0f75bb198aec7a6f7. Consequently a sparse twelve-seven board could not contain an eight-six subset.

## Configurations without an eight-site six-distance subset

Every eight-point subset uses seven distances. Thus the diameter graph needs a vertex cover of at least five: deleting four covering points would leave eight points without its diameter. On its strictly convex endpoint hull all diameter chords meet pairwise. Exhausting the subsets of pairwise intersecting chords, with full endpoint coverage and dihedral equivalence, yields the following breakdown. Each non-diameter edge has rank in 1..6 and each diameter edge has rank 8. Rank 7 is an unused value inserted between these groups.

| Diameter endpoint count | Possible types of cover at least 5 | Exact closure |
| --- | ---: | --- |
| 2 through 8 | 0 | chord-family enumeration |
| 9 | 1, the pure C9 | 15,084 side bracelets, of which 7,530 pass the 3-edge chord comparison; all fail geometry |
| 10 | 22 | 24,477 rank branches, all closed |
| 11 | 99 | 98 of cover five, plus the pure C11 of cover six |
| 12 | 375 | 330 of cover five, plus 45 of cover six |

At order 9 all four possible side ranks are included. The assignment of three-edge chords uses the monotonicity from thirteen-without-eight-six.md; the four-edge chord comparison is derived in diameter-path-monotonicity.md. The C9 replay is `node thirteen-cycle-side-words.js 9 32 --paths` with the grader at 05c27357b084c6f4b50c0d122701b2df02ef32a9, and its receipt is e4729ce34168bc714c5c4ebd80d362d388d01bc1. For eleven endpoints the 98 new cover-five types are bound by 2280b918240933770e8480c1da5bebe978759b96; for twelve endpoints the 330 new cover-five types all fail before branching. The C11 and 45 cover-six cases are the same endpoint checks already accepted in thirteen-without-eight-six.md; those checks only use the absence of a six-color eight-endpoint restriction, and their application is independent of the number of extra sites.

All 22 order-ten types contain the five opposite-pair diameter chords. Each type was checked with the complete seven-rank domains, exact hull rank order, quartet angle order, Gram and Ptolemy tests, the diameter-path comparisons, the eight-subset Hall constraints, and the directed dot-product inequalities in matching-direction-order.md. The complete per-graph table with rank-branch counts and decisive rules is complete-ten-endpoint-orbits.json at 1a5b4741adcc2f81c95ede7d1721e8de7d8065e5. Every graph closed before the allowed 6,500 nodes; the largest used 2,208. For a direct replay use `absoluteQuartets([9])[0].bits`, `diameterGraphs(10,5)` and `makeGrade(10,bits,6500,true,true)` from the named modules. The quartet/angle implementations are the immutable revisions at bd84d618672ea96fedd11982fc0fb87a5037b1fa. These exhaust all possibilities without an eight-six subset.

## Transfer to the Erdős 132 board

Suppose an original n-point one-rare-color counterexample uses at most eight distances. Whenever a diameter cover of at most n−12 exists, delete such a cover and retain exactly twelve points. The surviving set has at most seven distances and consequently contains one of the three features. If earlier work excludes each of the three features on the original board, that board is impossible. At n=17 the previously established original-board endpoint count is at most ten. Its diameter graph has a cover of at most five (also follows immediately by enumerating its intersecting chord family). At n=18 the analogous cover threshold is six. This completes the sparse cover case; it joins, rather than reapplies, the independent original-board endpoint and nonsparse feature results.

The computations cited above are exact finite physical arguments. Stock Lean has checked particular finite and scalar pieces, including the three four-old field tables, but a Lean declaration for the full arbitrary-plane twelve-point theorem still requires geometric and catalogue transfer.
