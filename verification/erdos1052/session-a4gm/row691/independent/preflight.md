# Independent source review for original packet row691

Session: `sess-20261214-0603-a4gm`. This is a source preflight, with no numerical or Lean acceptance claim.

## Exact source and table binding

The owned claim is `f555f82d526e2975dabb5fd63c0d021a2b0c4e55`. Immutable original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary18341.lean`, Git blob `a811989071cb1fe59caba6aafca78a91620e1358`, 1,124 UTF-8 bytes, SHA-256 `366948b7e52f85d077834a5e66fa59f999eca8da3108d766be488fb336413fe3`.

I independently fetched that source and the original `PureNumericDefault.lean` (350,975 UTF-8 bytes, SHA-256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`). Parsing its explicit ordinary row list and all 22 concatenated ordinary cell lists gives 849 entries in each. Ordinary index 581 is base 18341 and the exact original full hexadecimal certificate. The detailed record stores that literal in full.

Integer decoding gives 1,065 certificate bits, 1,058 packed-word bits, cut exponent 52 and cutoff 4,503,599,627,370,496. The nonzero packed word encodes 724 actions: 59 digit-zero, 275 digit-one and 390 digit-eight actions. These counts do not establish that all pending states close. Any zero-word tail must still be generated and kernel checked.

## Original contract and cut52 review

The original test fixes configuration exponent 53 and mode ordinary. Its starting depth is 55, independent of the encoded cut exponent. The required start cursor remains `([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], cell >>> 7)`; the endpoint must be exactly `([], 0)`. The original exception filter, full state fields, fraction numerator and denominator, option values and list order must be preserved.

Cut exponent 52 changes the `fastTable` cutoff to `2 ^ 52`. It does not change the configuration to exponent 52 or reduce the starting depth. The verified bridge retains all four original guards: valid configuration, positive base, cutoff greater than four, and positive tail-cap denominator. The immutable original `WitegDyadicSingle.run` imposes no additional row-specific cutoff premise. All four guards and the entire traversal still require actual Lean proof.

The reused generic `Row696.Composition` theorem quantifies over arbitrary config, price, states, words and fuels; its namespace does not restrict it to base 18593. It composes exact returned cursors, including empty pending lists, zero fuel, zero words and failure cases. No change to that proved module is required.

## Required final checks

The stable public names are `E1052SessionA4gm.Row691.position`, `accepted` and `closed`. The independent ExpectedTypes module must restate the exact original position and full-literal Boolean acceptance, plus `(WitegForest.searchMode 18341 53 WitegForest.Mode.ordinary).unresolved = 0`.

Native generation is witness production only. The final candidate must fix the actual emitted edge count and all segment fuels before the proof CI is reviewed. Retain 1,800 MiB Lean heap, 2,200 MiB process-group RSS and 300 seconds per command. Require all exact strict compiles, independently executed native checker replays and ordered standard-only named axiom reports before acceptance. The existing row696 scanner reports remain part of the inherited output contract.

No row acceptance, registered H3, root theorem, official stock run or upstream publication is established by this preflight. All proof sources and harnesses remain owned by the assigned peers; this file records independent review only.
