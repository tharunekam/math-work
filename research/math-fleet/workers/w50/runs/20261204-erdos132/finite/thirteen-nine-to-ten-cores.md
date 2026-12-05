# A ten-site core survives in every classified matching extension

In the thirteen-site case with seven lengths, losing one colour on removing three vertices leaves a ten-site set with at most six lengths. All 1,129 labelled candidate extensions in the nine-site matching branch have this property. On each of the 470 selected field orbits, the exact candidate generator was rerun on the published nine-site data. It recovers all 12,863 four-site choices, of which 1,129 obey the distinguished four-edge matching and seven-length constraints.

For each surviving extension, all 78 unoriented edges were ordered by the lexicographic pair of endpoint indices. Colours were normalized by their first appearance. The witness table encodes the edge word least-significant octal digit first, a three-vertex mask and one absent colour. Any two of the ten retained sites have a colour different from the indicated one. The original set uses seven colours. Thus the retained set uses at most six.

Across the 1,129 labelled words there are 35,591 successful three-point deletion masks. The minimum is one and the maximum is 166. A second implementation enumerated vertex covers of each colour by branching on the endpoints of the first uncovered edge, padded each cover to size three and took the union over colours. It recovered the exact success count for each individual configuration. The 72 multiplicity profiles in this branch all appear in the independent ten-site-core enumeration. Of the candidate words, 359 have three rare distances, 655 have four, and 115 have five.

Consequently, **for the thirteen-site lower bound it suffices to exclude the classified ten-core cases, once the nine-site pattern classification and extension list have been transferred to ordinary Euclidean configurations**. The finite table and its explicit deletion witnesses isolate that remaining completeness argument. Counts here concern indexed extensions with distinguished colours and allow congruent copies.

Reproduction uses the preceding `receipts/thirteen-independent-replay.json` as the orbit index and the `seven-distances` directory from `alonamit1729/planar-distance-sets@2291ca086a40cbe91af37edcaaa608d5d0b4cab1`.

```sh
node checks/thirteen_matching_ten_cores.mjs seven-distances receipts/thirteen-independent-replay.json regenerated.tsv
cmp regenerated.tsv receipts/thirteen-nine-explicit-ten-cores.tsv
```
