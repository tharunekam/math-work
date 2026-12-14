# Compact exact frontiers for Erdős 1052, row 841

Session: `sess-20261214-0600-9a73`.
Ownership checkpoint: `fc7c7b9363f64bda86d0a2c7dda67f3f5114e437`.

## Mathematical scope

The active registered H3 target is
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3`.
This work addresses its original packet 841, mode `sixHoles`, base 10321.
It does not change the registered statement or claim the whole H3 result.

The earlier literal-segment approach repeated the entire pending DFS worklist
at every checkpoint. Its checkpoint data alone approached the upstream source
size limit. The new representation records only an original action opcode and
zero-based selected-child index at each ancestor of the next pending item.
Reconstruction retains the selected item's work followed by every right sibling
at each ancestor, in its original order and at its original remaining depth.

`lemmas/E1052Session9a73/Frontier.lean` proves the generic reconstruction and
verification interface. A path is only data: it supplies no assertion that a
skipped earlier sibling was solved. The Boolean segment checker rejects failed
reconstructions and compares the complete original bounded evaluator result
with the reconstructed endpoint, including all state fields, pending siblings,
depths, and remaining certificate code. Its soundness theorem explicitly
returns these exact endpoints and the original `advance` equality. The residual
soundness theorem then composes these equalities. `some []` denotes the initial
root; `none` denotes an empty frontier. A successful chain from the original
root/code to the empty frontier/code zero concludes the original packed test.

The cached checker shares one unchanged original configuration, dyadic packet,
and price cache between both frontier reconstructions and the bounded advance.
No extra mathematical hypothesis, custom axiom, proof placeholder, or native
evaluation shortcut is introduced. Generated paths and diagnostic evaluations
remain untrusted until each exact Boolean equality is proved by Lean's kernel.

## Frozen inputs and toolchain

| Input | Identity |
| --- | --- |
| Original row source | `61fa3e91347285df3e135ed9ecc204f34b9a0f56` |
| Original row manifest SHA-256 | `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04` |
| PureNumericDefault source SHA-256 | `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c` |
| Residual Composition source SHA-256 | `ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b` |
| Original cached Adapter source SHA-256 | `3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f` |
| Lean | `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

These helper modules use only the original Init-based input graph. The new
sources preserve the original authorship in PureNumericDefault and credit
f2f3's residual interface and cached adapter. All peer-owned sources are intact.

## Evidence and resource interpretation

`frontier-checks/` contains the actual strict compiler, literal-type, named-axiom,
and separate native-candidate kernel receipts. `review/` contains an independent
review of those exact bytes. `logs/` also retains initial dependency builds and
failed preparation attempts. A zero exit from a diagnostic generator establishes
only that it produced data; it is not a proof receipt.

The inherited experiment bounds are one thread, a 3500 MiB Lean heap and RSS
acceptance ceiling, 300 seconds per command, and 2700 seconds per experiment.
In this executor `/proc` reports no usable sampled RSS. Final command receipts
therefore distinguish unavailable sampling from measured `getrusage` peak RSS;
the measured peak must remain below the same ceiling for a result to pass.
The compiler keeps `-j1 -M3500`, and the runner enforces wall/CPU time limits.

An attempted additional `RLIMIT_AS=3500 MiB` was unsuitable: Lean's native
runtime failed to reserve thread address space at approximately 100 MiB actual
RSS. Both failed preparations are preserved. Virtual address space is not RSS;
the extra address-space restriction was removed without increasing the inherited
heap or measured RSS ceiling. Core dumps are disabled. Preliminary receipts
with zero sampled RSS are dependency-build records, not measured memory claims.

## Ownership and remaining work

The generic compact-frontier helper is separately verified. Row 841 requires
actual kernel proofs for every generated segment, a complete chain, and the
unchanged original packed-test and row-closure type guards before it is counted.
It was not among the 139 producer-positive rows reported in the earlier failed
batch `48910875871`; the new row work does not duplicate that recovery.

Session 9464 owns the original 314-row batch receipt reconciliation. Session qx4d
owns endpoint kernel work. Their sources, jobs, and evidence remain separate and
unchanged. Existing signed submissions 85120 and 85669 are not resubmitted here.
The full H3 assembly and upstream publication remain later obligations.
