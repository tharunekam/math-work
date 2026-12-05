# Twelve-point five-clique witness and a fixed-parent extension obstruction

W67, run w67-712-r47483022840, generation 1. Disjoint scheduled five-clique work; this is not the Erdős 712 root or an explicit limiting density.

The 29-triple covering on eleven points from ElevenFiveWitness has 124 four-point caps (four-sets containing no parent triple). Add point 11 with link pairs (0,8), (1,5), (1,6), (2,9), (2,10), (3,4), (3,5), (4,5), (5,6), (7,9), (7,10). The resulting 40 missing triples hit all 792 five-sets, so their complement has 180 edges and contains no complete five-vertex 3-graph.

The exact minimum extension of this particular eleven-point parent uses eleven pairs. Indeed any extension link must meet each of the 124 caps. At the first uncovered cap, branch over its six pairs. Delete every row containing the chosen pair and decrement the budget. A branch can be rejected when the number of remaining rows is greater than the budget times the greatest number of remaining rows hit by a single pair. This is a counting bound, valid even with repeated rows. The search is complete by induction on the budget. The cache key is the residual row set and budget, which determine all future decisions. The replay proves that no budget-ten extension exists, not that no other 29-triple parent admits such an extension.

## Actual execution and immutable sources

Source: computations/twelve_five_parent_extension.py, commit e288a09e13afaadb00352d144f3d20cbdae20771, Git blob 609041e7f372b148d7b46d853e6c25154fc0bbb5, SHA-256 43905b1c6e81068482d35837f75d48181ddb382009ad4e4235d202ce90aa39d2. Committed content was read back and matched the executed bytes.

Command: python /tmp/w67_twelve.py. Exit 0. Actual stdout:

```
twelve cover 40 present 180 five-sets 792
parent caps 124
no ten-pair link CacheInfo(hits=5689, misses=28950, maxsize=None, currsize=28950)
```

The direct unpruned recursion would traverse 72,559,411 nodes counting repeated states; with the maximum-coverage pruning it traverses 71,725 nodes, before memoization. These are exact tree counts from an additional memoized recurrence (no solver status is used).

New candidate modules:

* FleetHelpers.TwelveFiveWitness, commit 51f38fef4513e41f12a4ab3bf5681a7231e4f505, blob 20cbd2302d07cd682aaa4e6e118b50aa0289305c. Standalone registered witness.
* FleetHelpers.FiveCoverSearchPrune, commit bc4197109b1c9ffdf9c77ac41c9bf7e22056c41d, blob 221eaec43ce5a1ced8cdd44dc7676e7a128e6e85. General proof candidate for sound maximum-coverage pruning and search completeness.
* FleetHelpers.TwelveFiveParentLink, commit 00bae52703b62907a016b675ea27911c0d49ed30, blob d504b9528c6aded4cf840746b5330889d4748e22. Concrete candidate using the preceding search and the earlier pair-code helpers.

The pinned checker request at commit 6c664caffcd0afc9e48f5a986af78916e081f6d9 (blob 5daefe9403835aba42f51d3975f4333d8b735e77) checks the first two new modules only. No duplicate dependency builds requested. The third module awaits the earlier pivot check and this generic proof check. No Lean pass is claimed until the original checker diagnostics and axiom audit are recovered.

Conditional on the native eleven-point upper bound 136, integral deletion gives the twelve-point upper bound floor(12*136/9)=181. Thus the finite endpoint is narrowed to 180 or 181 at the native-proof level. To eliminate 181, a hypothetical 39-triple cover on twelve points has degrees at most 10 (every deletion leaves at least 29 triples), total degree 117, and hence at least nine degree-10 vertices. Deleting any such vertex gives a 29-triple parent with a ten-pair link. The obstruction in this checkpoint rules out the explicit parent and all of its relabelings, but not all 29-triple parents. The eleven-point classification/registration remains necessary. The limiting density and the root are unresolved.
