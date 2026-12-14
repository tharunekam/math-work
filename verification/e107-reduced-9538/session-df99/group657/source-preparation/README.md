# Group657 exact source preparation

Session: `sess-20261214-0410-df99`.
Owned scope: `e107_group657_exact_closure_df99`.
Claim commit: `6f2b26ae6b8ac036ea79c675fb952be67cda6e81`.

Exactly ten claimed Lean files were prepared under
`lemmas/E107SessionDf99/PacketGroups/Group657/`: the original reduction10,
four original leaf copies, four separately namespaced validation copies, and
one exact composition theorem. The claim and all six pinned source rows were
authenticated against the original packet manifest at immutable commit
`b6e1c930043bbd5dbd883a7db46735e5ce6b2135` before writing.

The intended conclusion is `E107Group657Df99.closed`, with the exact original
third-quadrant `.H2` as its type. Its body applies the unchanged reduction10
`.main` to the four original solutions in order:

| Original leaf | Cases | Validation namespace |
| --- | --- | --- |
| leaf23 | `[657,671)` | `E107Group657Leaf23_Df99` |
| leaf24 | `[671,682)` | `E107Group657Leaf24_Df99` |
| leaf25 | `[682,702)` | `E107Group657Leaf25_Df99` |
| leaf26 | `[702,716)` | `E107Group657Leaf26_Df99` |

Each of the five stock copies differs from its pinned original by exactly one
`!` inserted in the original module-comment marker. Removing that byte recovers
the complete original source, including proof data, theorem types, and credits.
Each validation copy adds precisely 64 namespace bytes around the repaired
original; removing those delimiters recovers the repaired source exactly.

The 1277-byte closure adds no premise and disables implicit variables. The
largest owned source is 491358 bytes, below the unchanged 524288-byte cap.
The source-token inventory contains no `sorry`, `admit`, custom axiom declaration,
`unsafe`, or `native_decide`. These are preparation checks, not a substitute for
the canonical checker or kernel.

## Reproduce

From the workspace root:

```sh
python3 audit/group657-sources-df99/prepare_sources.py \
  --repo e107 --out audit/group657-sources-df99
```

The reproducer authenticates immutable inputs, verifies every inverse, and
refuses to overwrite any owned path containing different bytes. It writes only
the ten exact paths listed in the claim and its own preparation evidence. It
does not commit, edit the ledger, push, or activate a workflow.

`source-manifest.json` records all source identities, exact original inputs,
staging modules, wrapper names, intervals, targets, inverse operations, and the
reproducer identity. `prepare.stdout.json` and `prepare.stderr` preserve the
actual successful preparation output and empty stderr.

## Pending prerequisite and acceptance boundary

The peer Root remains unchanged and was authenticated read-only. The original
third-quadrant source was also authenticated read-only. Session
`sess-20261214-0409-8738` owns the compatible third-quadrant candidate at
`lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean`; this preparation
neither authors nor edits it. Its immutable source binding and independent
review remain for the gate agent once the peer candidate is committed.

No Lean compilation, kernel replay, canonical stock acceptance, or completed
Group657 proof is claimed here. The exact source files are ready for independent
review and the complete four-leaf canonical gate.
