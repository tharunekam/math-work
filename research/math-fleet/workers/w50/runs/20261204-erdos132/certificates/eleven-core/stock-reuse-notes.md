# Reuse of the stock physical catalogue for the eleven-site exceptional roots

The 433 Gram-leaf uses in the thirteen exceptional root modules involve 98 distinct small diagrams. For 95 diagrams the previously checked catalogue predicate `ReducedExcluded.excluded` is true. Six-site diagram 2792 is covered by `SixForbidden.all_impossible`. For the other two diagrams, 6000 and 6001, sites 2, 3 and 4 simultaneously lie on circles with distinct centers at sites 0 and 1. The two-circle intersection theorem excludes both. The 15 remaining leaf uses already reduce directly to main eleven-site roots.

The 96 original catalogue words use two bits per edge. The new leaf words use three. The comparison in `ExceptionalCataloguePage0.lean` through `ExceptionalCataloguePage7.lean` checks each upper-triangular digit pair. The generic physical transfer in `finite/ExceptionalCatalogueTransfer.lean` assigns distinct negative values to unused entries of a four-colour catalogue palette. Every used entry is a positive squared radius. The two extra diagrams are treated in `finite/ExceptionalTwoPins.lean`.

The checker restores the 13 SHA-locked source/object bundles from the earlier nine- and ten-site theorem. It produces separate axiom audits for all 98 diagrams and all 433 physical leaf contradictions. The source and numerical crosswalk are pinned by commits e54a6b5bb0a0f5b1d24144577531950fc01c8a35 and 5f1c8966787a8a10fe20b0b702097808bc7bc6b9. The hosted grade for commit ff88d9d2e5944141bc721b5832d8b71e8d859cdb is run 47782462447.

To produce the 13 stock leaf modules and replacements for the original 13 `ExceptionalBlocks*.lean` modules, run from the problem run directory:

```sh
python checks/adapt-eleven-stock-blocks.py . /tmp/eleven-stock-blocks --adapt-existing
```

The generated replacements retain every existing `blockedNNN` theorem name, statement and the proof of each of the 15 main-root cases. They replace the 433 signed-algebra uses with direct invocations of the corresponding stock physical contradiction. All original signed inputs are also retained for independent checking.
