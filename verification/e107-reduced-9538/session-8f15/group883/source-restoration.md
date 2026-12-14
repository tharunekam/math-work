# Group883 exact source preparation

Session: `sess-20261214-0409-8f15`. Scoped claim: `b24c887a00477d12b73e83d365cf88ff9779b2ae`.
Original packet: `b6e1c930043bbd5dbd883a7db46735e5ce6b2135`.

Prepared exactly nine Lean sources: the original conditional fourth-quadrant
`Quadrant.lean`, then for cases `[883,990)` the original
`Intermediate.lean`, `Leaf33.lean`, `Leaf34.lean`, `Leaf35.lean`,
the three corresponding `Validation/Leaf*.lean` copies, and
`Validation/CloseGroup.lean`.

The five stock copies differ from original reductions12/14 and leaves33–35
only by one inserted `!` in their opening module comment. Deleting that
marker restores every original byte and the original Git blob and SHA256.
Each validation leaf adds only one namespace opening after the module
comment and its matching closing command. Removing those additions
restores its stock copy exactly. All original private certificate data,
proof terms, imports, options, mathematical statements, and credits remain.

The new closure applies original `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H4_R2_H2_R1.main` to the three namespaced
`OMA.solution` terms. Its exact conclusion is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H4_R2.H2`, the original
fourth quadrant obligation `[883,990)`; it adds no hypothesis.

`source-manifest.json` records all nine immutable candidate identities,
the five original source mappings, wrapper modules, theorem names,
intervals, and the unchanged read-only Root prerequisite. The owned
fourth-quadrant copy retains exactly its two original hypotheses for
`[768,883)` and `[883,990)`; it does not prove either missing sibling or an
unconditional quadrant. Its early exact source reversal is recorded in
`quadrant-source.json`. Reproduce this source comparison from the repository
root with:

```sh
python verification/e107-reduced-9538/session-8f15/group883/prepare_sources.py --check
```

Status: **source restoration passed; Lean has not been executed**.
No stock, native compiler, independent kernel, or Group883 acceptance is
claimed. The parent's separately reviewed genuine gate must establish
those results before this scope can be marked proved.
