# An infinite physical family rejected by all four earlier host tests

For every word X beginning and ending with 1 and containing an interior 3, the executable W19AnalyticCover.recognizes returns false against Y consisting of |X|−1 twos. This holds for every length. The S test would require its Y prefix to fit under the final 1, forcing the pivot to be the initial 1; that pivot cannot bound the 3. The U test fails by the corresponding argument at the final 1. An adjacent global maximum must have height 3, and its adjacent right heights are 2.

W19FlatTwoBeyondAnalytic.family gives both the rejection and the positive physical certificate whenever X is a nonempty string of initial ones followed by 3, an arbitrary ternary suffix, and a final 1. There are no bounds on the initial run or the suffix. The two profile lengths differ by exactly one. Its certificate feeds the ordinary fixed-record winning-game triangle theorem. W19FlatTwoBarrier supplies the physical construction and is in the earlier FLAT_TWO_FINISH packet.

This result addresses fixed records only. The remaining flat-two words may start at 1 and pass through 2 before reaching their first 3.
