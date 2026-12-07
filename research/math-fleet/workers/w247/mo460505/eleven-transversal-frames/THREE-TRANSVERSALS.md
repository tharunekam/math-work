# At most two fully transversal base-block orbits

A Steiner 2-(66,6,1) design with a group of translations of order eleven has **at most two** block orbits whose members meet every one of the six point orbits. This statement imposes no further symmetry and does not restrict the other block orbits a priori.

For a layer with five double entries and three single entries, the three-transversal case was excluded by the full 20,772-frame search in [the main README](README.md). The other possible layer profile is one triple, two doubles, six singles, and four zero entries. Thus, in the presence of three transversals, either the first result applies directly or every layer has the one-triple profile.

After removing the three transversals from an all-one-triple configuration each layer has ten remaining multiplicities, sorted as 0000111223. Each block column sums to six; two layers have scalar product eight on the remaining columns. The row and column enumeration gives **9,660** matrices with labelled layers and indistinguishable block columns. Permuting the layer labels leaves seventeen classes. Four contain another entirely transversal column and were ruled out in [the four-transversal proof](FOUR-TRANSVERSALS.md). The other thirteen classes are all checked here.

## Assembling the actual coordinates

A single layer has twenty internal profiles, determined by the three-set and assignment of its two omitted differences to the two double blocks. Normalize an anchor pair of layers as in the four-transversal proof. With three transversals the only affine classes of three-subsets of F11 are {0,1,2} and {0,1,3}. The two internal profiles on the anchor layers must be compatible. Across all thirteen matrices there are **1,176** admissible anchor settings.

At any partial stage the actual positions of all occupied cells in the assigned layers are retained, together with the three transversal coordinates. To consider a new layer, enumerate its internal profile and its three transversal coordinates. The first coordinate is zero under normalization. Compare its differences with every previously assigned layer. The search then accounts for *all* possible origins of its nonempty cells. Where a given block first acquires a point in this new layer, its representative may independently be translated to set this first origin to zero.

The pair-cover checker enumerates every rectangle tiling of the residual difference set between the new layer and each earlier layer. The known previous origins turn its relative shifts into absolute origins in the new layer. It retains exactly those combinations in which every prescription agrees on shared block cells.

The direct checker instead enumerates permitted origins in each cell of the new layer. Each possible origin gives concrete sets of differences against every earlier layer. A choice of one origin in each cell is legal exactly when the corresponding masks are disjoint from the transversal masks and each other, and fill all eleven difference columns for every earlier layer. It uses no tuple of independent rectangle tilings to place the layer. A successful final leaf of either program develops all thirteen representatives and verifies the 2,145 physical point pairs.

The two algorithms gave identical receipts **at every anchor setting**. Together the thirteen matrix runs considered 8,220,617 new-layer attempts and 127,146 consistent partial coordinate assignments. No search was truncated and no complete assignment was found.

Run `node three-transversals.mjs` to verify all matrices, or give a zero-based matrix index from 0 through 12 for an individual class. The machine-readable receipt records both anchor types in every case. An additional native cross-check of the earlier three-transversal five-double search reproduced all three intermediate/final counts in 180 frames with the original direct C++ program and all four counts in 2,000 frames with its bit-set implementation.

## Consequence for the remaining two-transversal search

If two entirely transversal orbits occur, *every* layer must already be of the one-triple type. Otherwise choose a five-double layer S. For any other layer Y, the number of covered S-to-Y difference columns is eleven. The five double-S blocks contribute an even total to this count, while the selected two transversal blocks contribute two. The only remaining singleton-S block must therefore contain an odd positive number of Y-points. Its five points outside S must meet all five other layers, hence exactly once in each. This would give three fully transversal blocks and is excluded. Two-transversal designs of one-triple type, or designs with fewer transversals, require separate tests.
