# Row841 integration handoff for H3 assembly

Session: `sess-20261214-0600-9a73`. Intended integrator: assembly owner `b3e8`. Scope: `h3_row841_segmented_completion_9a73` within `Erdos1052.erdos_1052`. This handoff does not claim assembly ownership.

## Verified source and row identity

The [full hosted run 49235246875](https://github.com/tharunekam/math-work/actions/runs/49235246875) completed successfully against immutable source head `5ff89a09e05b3a7130d4c9562bd5d4485df0fa12`. Root/audit_prs authenticate the complete command, resource, object, and receipt evidence separately. This handoff independently confirms the exact proof contracts and source identity at that head.

- Original packet index: **841**.
- Mode/base/exponent: **`.sixHoles`, 10321, 53**.
- Original table index: **32** in `sixHoleRows` and `sixHolesCells`.
- Original source: [`lemmas/E1052H3Ced9/remaining/CellSixHoles10321.lean`](https://github.com/tharunekam/math-work/blob/61fa3e91347285df3e135ed9ecc204f34b9a0f56/lemmas/E1052H3Ced9/remaining/CellSixHoles10321.lean), SHA256 `e04e8eca6cba43fce22bb63f5e5c3672a9233c06bfa0856fe4b5efb15e391745`.
- Original namespace: `E1052H3Ced9.Remaining.SixHoles10321`.
- Certified export namespace: `E1052Session9a73.Row841`.

## Import and proof exports

Use this single selected import:

```lean
import lemmas.E1052Session9a73.Row841.Final
```

The existing exports have these closed signatures, using the committed constant `E1052Session9a73.Row841.cell`:

```lean
open WitegForest WitegNumericInstructions WitegRejectedCover

example :
    sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some E1052Session9a73.Row841.cell :=
  E1052Session9a73.Row841.position

example :
    test .sixHoles 10321 E1052Session9a73.Row841.cell = true :=
  E1052Session9a73.Row841.accepted

example : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  E1052Session9a73.Row841.closed
```

These theorems add no binders or assumptions. For an existing goal containing the original hexadecimal literal, the corresponding proof body is already checked in [FinalAudit.lean](https://github.com/tharunekam/math-work/blob/5ff89a09e05b3a7130d4c9562bd5d4485df0fa12/verification/erdos1052/session-9a73/h3-compact/row-proof/FinalAudit.lean):

```lean
-- Original literal position goal:
simpa only [E1052Session9a73.Row841.cell] using
  E1052Session9a73.Row841.position

-- Original literal `test .sixHoles 10321 ... = true` goal:
simpa only [E1052Session9a73.Row841.cell] using
  E1052Session9a73.Row841.accepted

-- Original search-closure goal:
exact E1052Session9a73.Row841.closed
```

The audit's exported canonical literal contracts are `E1052Session9a73.Row841Audit.exact_original_position`, `exact_original_test`, and `exact_original_closure`. Its source was staged as module `FinalAudit9a73` by the gate; production assembly needs only the Final import and the proof exports above.

## Complete selected source closure

The [frozen manifest](https://github.com/tharunekam/math-work/blob/5ff89a09e05b3a7130d4c9562bd5d4485df0fa12/verification/erdos1052/session-9a73/h3-compact/row-proof/hosted-gate/manifest.json) lists every source path, staging path, import list, byte count, SHA256, and Git blob. The production proof closure contains **24 modules / 465852 bytes**. The successful gate additionally includes the literal and named audits, for **26 modules / 483129 bytes**.

Required common modules:

| Repository source | Lean module |
|---|---|
| `verification/erdos1052/session-9a73/h3-compact/row-proof/hosted-gate/inputs/PureNumericDefault.lean` | `PureNumericDefault` |
| `lemmas/H3ResidualF2f3/Composition.lean` | `lemmas.H3ResidualF2f3.Composition` |
| `lemmas/H3SegmentedF2f3/Adapter.lean` | `lemmas.H3SegmentedF2f3.Adapter` |
| `lemmas/E1052Session9a73/Frontier.lean` | `lemmas.E1052Session9a73.Frontier` |
| `lemmas/E1052Session9a73/Row841/Checkpoints.lean` | `lemmas.E1052Session9a73.Row841.Checkpoints` |

Stage the exact numeric input as `PureNumericDefault.lean` at a Lean import root, as the manifest specifies. Its SHA256 is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. Reuse this module identity consistently; loading a second copy under another module name would redeclare the shared `Witeg*` declarations.

Also retain `lemmas/E1052Session9a73/Row841/Final.lean` and precisely these source modules in the same Row841 directory:

| Module basename | Supplied segment indices |
|---|---|
| `Segment060` | 060 |
| `Segment000` | 000 |
| `Segment119` | 119 |
| `Batch000` | 001, 002, 003, 004, 005, 006, 007, 008 |
| `Batch001` | 009, 010, 011, 012, 013, 014, 015, 016 |
| `Batch002` | 017, 018, 019, 020, 021, 022, 023, 024 |
| `Batch003` | 025, 026, 027, 028, 029, 030, 031, 032 |
| `Batch004` | 033, 034, 035, 036, 037, 038, 039, 040 |
| `Batch005` | 041, 042, 043, 044, 045, 046, 047, 048 |
| `Batch006` | 049, 050, 051, 052, 053, 054, 055, 056 |
| `Batch007` | 057, 058, 059, 061, 062, 063, 064, 065 |
| `Batch008` | 066, 067, 068, 069, 070, 071, 072, 073 |
| `Batch009` | 074, 075, 076, 077, 078, 079, 080, 081 |
| `Batch010` | 082, 083, 084, 085, 086, 087, 088, 089 |
| `Batch011` | 090, 091, 092, 093, 094, 095, 096, 097 |
| `Batch012` | 098, 099, 100, 101, 102, 103, 104, 105 |
| `Batch013` | 106, 107, 108, 109, 110, 111, 112, 113 |
| `Batch014` | 114, 115, 116, 117, 118 |

Final selects these dependencies automatically. Do not additionally import individual `Segment001`–`Segment118` modules other than the selected `Segment060`: their checked/transition declarations are already supplied by the batch modules. `Segment000`, `Segment060`, and `Segment119` are the three selected standalone modules. Keep the original single-segment sources available as immutable reference inputs for the existing gate, which checks every batch body against them; they are not additional production imports.

The original `CellSixHoles10321.lean` remains a pinned statement/certificate reference. Its old monolithic `decide +kernel` proof is not needed for this integration; use the verified exports above in the assembly-owned bridge.

## Preserved mathematical endpoints

Checkpoints binds the original root item to `(55, some ⟨2048, [31,223,607], WitegForest.Fraction.one⟩)`. Configuration is `makeConfig 10321 53 .sixHoles`; predicate is `WitegSingleExceptions.filter`; cutoff is `2 ^ (cell % 128)` (the original exponent is 57); initial code is `WitegNumericInstructions.expand (cell >>> 7)`. The price function is the original `WitegRawTerminals.valueAt` over `WitegDyadicFast.fastTable 10321 53 cut`.

All 120 transitions participate, totaling 3837 original actions. This includes four zero opcodes after the 3833 explicitly encoded digits. Completion has empty pending work and remaining code zero. Final discharges the original configuration, positivity, cutoff, and denominator guards before applying the unchanged `H3ResidualF2f3.test_of_residual` and `WitegNumericInstructions.single` theorems.

The mathematical Final body is byte-identical to the reviewed original assembly; only its import list changed for batching. The literal audit contains the original certificate verbatim twice, and the complete named audit contains exactly 254 unique expected names.

## Identity pins and verification boundary

- Final SHA256: `f43356cd14bd8f42be2e756b7b1c330cdf7473721ad39d9d0a2b9bab5bb9a4d6`.
- Final nonimport body SHA256: `efee46424bf424a633ec9205359042ef83a4bfc628d8b774e40f9ca729f5a847`.
- FinalAudit SHA256: `afb929088de5c2ab2a0526022d7afdf311e66768e531c72cb91338a38a30cb04`.
- FullNamedAudit SHA256: `85e5bb4bf9bc5fbf297cfa1581bb501f9e212963b730b7c3adc05a5360440d6e`.
- Checkpoints SHA256: `b0a5b1a63aa409266733145798b26ce75aeba65b84d4ab2ffa67072006d2c579`.
- Frozen full manifest SHA256: `d7c8517ab52e752a756540fd85939711ceaa9cd8eee0ed9580fec9d0bc893041`.

Use exact Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and the pinned Init-only custom dependency graph. The hosted gate checks each source and separately replays each newly built custom module, then checks the original literal contracts and all named axiom reports. Overall H3 and upstream submission still require the remaining proof obligations and the assembly owner's final exact-target verification.

## Exact closed certificate

`E1052Session9a73.Row841.cell` is definitionally this original numeral:

```text
0x7ff7ff7ff6beafffbffefed6ebd7a00fd7468fd4dfaec758ddeb0006ba8eeaf407f680df6ba03d7d5d7b5f47adf7dbef57fdac060ffad46dd5ed07a09b136ef5d5bea30103b5bab83a37d7dad6dd0075a0e8f7defb7efb7df77fffd5a36fbebaffadda0038e83f5d77abbf7feaedbd5daf401dadd07efd47efd5d400775b6eededfdf7ddfebfa80fabbdf7aeaf58000000e80003a0eb6bffedd5da3fed1b67bf63dfbf7bfef4f7efdeffbaffbfead7fbfd5d4076b741fbf51fbf575000007571efa3dfb7ffdfff7c75fdff77fdbffefc75fdff77fdbffefdff7bfd7ffd501f577bef5d5ffff5bfffeb63f5df7dfbfdfef5ffff51d7bb5e9d75befbdb7ef5ffff576eedebfbdfdb40001fbea0ea0eb68edbaf836d1dbaf8375bbbfa8e83bb6f50001df5007eb75d40075b41d06dbfabb76c75dbb76c0075b4636f576ed8ebb76ed831db6bfaeaebaef1bdf77d4000768fb5c0603d077abd737b5d63ed7bb7dfdeffffbfeffbfbfffefbfefeff7fffdff7fffdf57fdff6bd576babbfbebfec77b5ff5680e3bfd5ddfeaf6f41ffab53c7eaeef7aba0dd6eeaeeebd5b5dda00c75daf7fd5adf5fdfd1eef57f5fd6ffabfeaffefefffbfafbb77fb740001ebd6d1f57404eb47ebd6d1f575efbfd6fadf7a37f6bf5776bfb5001d76fbefabafab7ebfeffbfed5b63b4075b46d3ddef47d7d5bb5d776bdebbdaf7f7bdff6000c6bd8f6edb537b5b4007bd41d7f50103d1f5d1efbfbd7fdbb7dead004fdfb5efab41f1bf7abfffeaebffefefffb1bdef577affefeb7a3fd1803b1babfebf6edbeb5f51c76b7f7fb7f6dd7af6fefa3feadeb7f7dff6ffbd5a03e83eb5f7df6faeac1f7ea37ab7df6f7d5baf56fbaffaad000380307abaeb7b1f6aeeddeadd6fad07afb58ed63b5dbeb7ddf407a3adb5b5df7aeaeafbfffdbd5f6d39
```
