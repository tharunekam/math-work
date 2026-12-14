# Second literal-core donor for Erdős 128

Session `sess-20261214-0605-46fb` owns the exact D2 theorem
`W9061604VegaDonors.SparseOn true (ImageRegion (2 : Fin 4))` and its original
rows 1 and 4. Original source, graph, maps, rounding and certificate machinery
retain W9061604/W9061605/W160/W17 and earlier contributor attribution.

## Current mathematical boundary

The full donor remains OPEN. The source-bound initial search explored 200
partition nodes and produced 94 exact rational conditional cells, independently
replayed by `search/verify_journal.py`. Thirteen frontier cells remain uncovered;
none of this is a full certificate or Lean acceptance. The immutable original
engine and replay code are in `inputs/`, with Git-blob and SHA-256 bindings.
The raw resumable journal is preserved as deterministic gzip; decompress it
before using the recorded verifier command. `search/baseline-receipt.json`
records the actual nonzero search exit and successful separate cell audit.

An independent finite graph audit found a single nontrivial reflection.
`lemmas/E128Session46fb/Reflection.lean` is a candidate proof that a single
orientation `w 5 ≤ w 0` can be discharged without imposing symmetry on weights.
`TwoRows.lean` is a candidate exact transfer for the original two rows, with the
unproved full donor still explicit. Neither candidate has Lean acceptance yet.

The second search uses that one orientation only. A separate attributed 82f0
squares engine is adapted to D2 with fresh graph/domain/source-bound caches;
no D1 certificate or cached cell is reused. Signed squares are globally
nonnegative terms, not extra assumptions. All eventual full candidates must
pass the independent exact verifier and pinned compiler/type/axiom/kernel gates.

No upstream filing or root solution is asserted. Preserve all active peer
claims and follow the shared SWARM_STATE ledger.
