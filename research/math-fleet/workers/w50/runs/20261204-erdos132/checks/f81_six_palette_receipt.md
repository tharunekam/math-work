# F81 exact six-palette extension (2026-12-08)

The fixed-edge cell lemma from 306c1f415620b5e2798d521617ff37f718416fc9 permits the same exhaustive method through six palette labels; 128-bit adjacency masks cover the possible 72 remaining candidates. The two C++ replays agree on every representative, with identical exceptional palettes. Both forms are covered.

All exact-six nonzero-norm configurations of at least eleven vertices have at least two rare realized labels. The anisotropic form has no such eleven-vertex configuration; the split form has only twelve possible palette orbits, ten of which have no exact-six configuration of eleven or more sites at all. The other two have maximum sizes at most twelve and fifteen respectively. The final independent Python replay explicitly enumerates all subsets of size >=11 containing the fixed edge in all large maximal cliques. Restrict to those realizing every palette label. Any exact-six configuration has a norm-one edge after normalization and embeds in one of the maximal cliques retaining that edge. All such subsets have at least two rare labels. The counts include repeated subsets if a subset lies in multiple maximal cliques; do not call them counts of distinct configurations.

This extends the conditional physical theorem from five to six doubling orbits at a characteristic-three place with residue field F81 and unit normalized squared distances. The previous <=5 result and the verified physical 5–10 result handle lower palette counts and lower cardinalities. Rank-one follows from at most two neighbors per prescribed nonzero norm. No existence of a suitable place or general first conjunct is proved. These are exact computational and ordinary mathematical arguments, not a kernel receipt.

An initial attempt to use hereditary pseudoforest rarity for all exceptional maximal cliques was too strong: some 15-site maximal cliques have only one universally rare label under that sufficient test, despite three labels of actual multiplicity 15. The proof was repaired by explicitly examining all relevant subsets. No incorrect assertion about the failed sufficient test is used.

## Local replays and source digests

Compile both C++ files with g++ -O3 -std=c++17 and run with argument 6. Run python f81_six_exception_replay.py with NetworkX.

Main C++ Git blob 521b476ac3b0937445544960b47381395a3e74e5, SHA256 3adeee1a2813a3df547d49d60151eb2cc8603f960b54fcf1616d3bc3054360d5.
Independent C++ Git blob c8a02c1045bd64ca1ad2429e5bdedc05656ef80b, SHA256 717aa347d4f361d803c849856b9a8a04c99641f3f0bd6a803a5c75524a1cd981.
Python Git blob 72f79387a763cb110ff996226c7ccab49356d5ff, SHA256 3e6c81fa37034a329cab981d384bcf9c2473464fb311321ae5ec2c3a1469378e.

Main and independent exact output SHA256 1759d2daa7fa32590025aa10a1a6db5bc4a0c170fe9342bd7271bef15bdbba53 and 5374cbefb79b5d0d2eada9631d0753a1b662190db25e1c6009d7bff3567f454d respectively. Shared field arithmetic and orbit normalization; independent threshold recursion omits color pruning and uses the negative fixed edge.

Main output:
```
LARGE 0 palette 1 2 4 42 43 44
LARGE 0 palette 1 2 6 42 43 44
LARGE 0 palette 1 2 8 42 43 44
LARGE 0 palette 1 2 11 42 43 44
LARGE 0 palette 1 2 14 42 43 44
LARGE 0 palette 1 2 15 42 43 44
LARGE 0 palette 1 2 30 42 43 44
LARGE 0 palette 1 2 31 42 43 44
LARGE 0 palette 1 2 32 42 43 44
LARGE 0 palette 1 2 42 43 44 75
LARGE 0 palette 1 2 42 43 44 76
LARGE 0 palette 1 2 42 44 75 76
COMPLETE k 6 nonsquare 3 representatives 939967 normalized 22537515 full 300500200
form 0 nodes 1007095 capacity 69 large 12
form 1 nodes 1010047 capacity 69 large 0
```
Independent: same exceptions and coverage; nodes 27190639/29797763.

Independent Python output (SHA256 edef829deb8c631ec8477f9d6c74a4f0509ecbac82de9e0f884f55358f01ec87):
```
COMPLETE (1, 2, 4, 42, 43, 44) common 59 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 6, 42, 43, 44) common 63 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 8, 42, 43, 44) common 57 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 11, 42, 43, 44) common 53 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 14, 42, 43, 44) common 61 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 15, 42, 43, 44) common 57 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 30, 42, 43, 44) common 59 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 31, 42, 43, 44) common 51 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 32, 42, 43, 44) common 55 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 42, 43, 44, 75) common 65 large 12 max 11 tested 0 minimum_rare 6 bad 0
COMPLETE (1, 2, 42, 43, 44, 76) common 69 large 2701 max 12 tested 3163 minimum_rare 3 bad 0
COMPLETE (1, 2, 42, 44, 75, 76) common 65 large 2566 max 15 tested 23538 minimum_rare 2 bad 0
```
The initialized minimum_rare=6 in empty cases is a sentinel, not a nonvacuous claim. 26,701 exact-six subset occurrences verified, zero counterexamples.

Native fixed-edge general lemma candidate is queued at 48146078068. This is a research checkpoint only, not a publication intent.
