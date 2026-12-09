# Nine-point six-distance cores in nine-distance planar sets

Let A contain nine distinct sites whose mutual distances take at most six distinct positive values, and suppose the entire board has at most nine positive distances. Its order is at most 21. At order 19 the board determines at least four rare distances, and at orders 20 and 21 it determines at least five. A rare distance occurs on between one and |A| unordered pairs.

The proof uses the [nine-site classification and its realizations](https://github.com/alonamit1729/planar-distance-sets/tree/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances/fifteen), covering all fixed records and both one-parameter families. All squared-distance fields are normalized up to similarity.

| Input | Exact extension bound |
| --- | --- |
| 499 fixed rational records | Maximum order 21; at least four rare distances at 19 and five at 20 and 21. [Complete real quadratic enumeration](rational/README.md). |
| 128 fixed nonrational six-color records | Maximum order 17. [Finite-field results with exact injectivity](fields/six-color-results.json). |
| Five fixed nonrational five-color records | Only row 219 reaches 19, with at least eight rare distances there. [Five-color results](fields/five-color-results.json). |
| Two fixed nonrational four-color records | Row 123 has maximum order 15; the regular-nonagon row has eight rare distances in its only order-19 residue branch. [Circle and bisector proof](fields/four-colors.md). |
| Moving five-color row 124 | Every order-19 or larger possibility is at one of four rational parameters and has at least five rare distances. [Exact specialization and whole-board record](https://github.com/tharunekam/math-work/commit/91ae3ae3cd1d6b680598212b90472d16119578fb). |
| Moving six-color row 520 | Maximum order 21 and at least five rare distances at each attained order 19 or higher. [Exact specializations](moving520/README.md). |

Finite residue distances may coalesce, but the specialized coordinate map is checked to be injective on distinct eligible physical sites. Each differently labelled rare residue class then contains a differently labelled rare physical class. The continuous cases use rational-function identities to isolate all exceptions, with no assumptions about the original coordinate field.

In a 19-site one-rare board all nine-site subsets must therefore have at least seven lengths. Every graph formed from any three of the nine realized lengths has independence number at most eight, hence vertex-cover number at least eleven. To apply this criterion it suffices to choose any three lengths and find nine sites avoiding all their edges, even when some of the three are absent from part of the board. At order 20 the original hypothesis of one rare length also forces at most nine distances, since the ten-color saturated profile would have unique diameter, an independently excluded case.

This is a conventional mathematical proof using a published catalogue and exact computations. The end-to-end Lean proof of unrestricted Erdős 132 still has the finite assertion outstanding.
