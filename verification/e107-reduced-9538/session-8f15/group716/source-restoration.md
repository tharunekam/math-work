# Group716 exact source preparation

Session: `sess-20261214-0409-8f15`. Scoped claim: `d7c0ca121346d285a4d892963dd362fc7a4dc702`.
Original packet: `b6e1c930043bbd5dbd883a7db46735e5ce6b2135`.

Prepared exactly eight Lean sources for cases `[716,768)`:
`Intermediate.lean`, `Leaf27.lean`, `Leaf28.lean`, `Leaf29.lean`,
the three corresponding `Validation/Leaf*.lean` copies, and
`Validation/CloseGroup.lean`.

The four stock copies differ from original reduction11 and leaves27–29
only by one inserted `!` in their opening module comment. Deleting that
marker restores every original byte and the original Git blob and SHA256.
Each validation leaf adds only one namespace opening after the module
comment and its matching closing command. Removing those additions
restores its stock copy exactly. All original private certificate data,
proof terms, imports, options, mathematical statements, and credits remain.

The new closure applies original `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2_H3_R1.main` to the three namespaced
`OMA.solution` terms. Its exact conclusion is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H3`, the original
third quadrant obligation `[716,768)`; it adds no hypothesis.

`source-manifest.json` records all eight immutable candidate identities,
the four original source mappings, wrapper modules, theorem names,
intervals, the unchanged Root, and the separately owned pending quadrant
prerequisite. Session8738 owns `reduction08` under claim
`9a3b705db20075c899e7fd09c14b8b2ff919282d`; its intended source is
`lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean`.
That path was unpublished at this source claim. This scope creates no
quadrant file. The genuine gate must bind and verify the owner's published
immutable source before acceptance. Reproduce this source comparison from
the repository root with:

```sh
python verification/e107-reduced-9538/session-8f15/group716/prepare_sources.py --check
```

Status: **source restoration passed; Lean has not been executed**.
No stock, native compiler, independent kernel, or Group716 acceptance is
claimed. The parent's separately reviewed genuine gate must establish
those results before this scope can be marked proved.
