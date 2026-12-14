# Group376 exact source preparation

Session: `sess-20261214-0409-8f15`. Scoped claim: `9844c2375f87c13b97d294d41313f461c0f39cac`.
Original packet: `b6e1c930043bbd5dbd883a7db46735e5ce6b2135`.

Prepared exactly eight Lean sources for cases `[376,434)`:
`Intermediate.lean`, `Leaf13.lean`, `Leaf14.lean`, `Leaf15.lean`,
the three corresponding `Validation/Leaf*.lean` copies, and
`Validation/CloseGroup.lean`.

The four stock copies differ from original reduction06 and leaves13–15
only by one inserted `!` in their opening module comment. Deleting that
marker restores every original byte and the original Git blob and SHA256.
Each validation leaf adds only one namespace opening after the module
comment and its matching closing command. Removing those additions
restores its stock copy exactly. All original private certificate data,
proof terms, imports, options, mathematical statements, and credits remain.

The new closure applies original `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2_H3_R1.main` to the three namespaced
`OMA.solution` terms. Its exact conclusion is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H3`, the original
Case373 quadrant obligation `[376,434)`; it adds no hypothesis.

`source-manifest.json` records all eight immutable candidate identities,
the four original source mappings, wrapper modules, theorem names,
intervals, and unchanged Root/quadrant prerequisites. Reproduce this source
comparison from the repository root with:

```sh
python verification/e107-reduced-9538/session-8f15/group376/prepare_sources.py --check
```

Status: **source restoration passed; Lean has not been executed**.
No stock, native compiler, independent kernel, or Group376 acceptance is
claimed. The parent's separately reviewed genuine gate must establish
those results before this scope can be marked proved.
