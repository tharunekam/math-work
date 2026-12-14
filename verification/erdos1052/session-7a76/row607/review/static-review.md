# Independent row607 proof review

Session `sess-20261214-0603-7a76`. Reviewer `/root/audit_swarm`. Source frozen at `c503ad715c581280379e25beb50f8b550babb3c8` after claim `1bda5234972f1604c9fc99f1f3bde27ce1e5e911`. Original statements come from `lemmas/E1052H3Ced9/remaining/CellSixHoles22621.lean` at `61fa3e91347285df3e135ed9ecc204f34b9a0f56`.

## Finding

The static review passes. The candidate preserves all three original, unparameterized theorem signatures: table position 66 for width 22621, the exact original packed `.sixHoles` test, and `(searchMode 22621 53 .sixHoles).unresolved = 0`. No premise or target is weakened. The independent `review.Row607Contract` module names the original definitions directly and repeats the complete original packed literal. Kernel acceptance remains pending the canonical runner; this review is not a Lean acceptance receipt.

## Input and proof-chain checks

The original cell and numeric source were authenticated against immutable commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` by Git blob IDs. The residual composition and adapter were authenticated against claim commit `1bda5234972f1604c9fc99f1f3bde27ce1e5e911`. Candidate `Cursors` and `Final` match their remote Git blobs at `c503ad715c581280379e25beb50f8b550babb3c8`; all 21 local generated source files match the frozen generated manifest. Full input/source hashes and exact signatures are recorded in `static-review.json` and `independent-input-binding.json`.

Independent packed-word decoding gives 591 actions: 30 zero digits, 176 one digits, and 385 eight digits. The cutoff is `2^55 = 36028797018963968`; the original initial state has depth 55, lower bound 2048, tags `[31, 223, 607]`, and fraction `1/1`. The original table row and cell at index 66 both match the expected literals. A separate parser checks every field of all 20 emitted Lean cursors against the trace, including child options, depths, lower bounds, tags, numerators, denominators, and the complete remaining code.

Each of the 19 segment theorems has the exact `checkSegment` target for adjacent cursors, the original filter/configuration/price cutoff, and fuel 32. Each is proved with `decide +kernel`. The final theorem uses all 19 adjacent residual equalities in order. Its last residual reduces by `rfl` because `cursor19` is literally `([], 0)`. The original packed expansion is connected by the checked `initial` theorem and the original cutoff by `cutoff_exact`. All four configuration requirements of `test_of_residual` are proved, and the unchanged original `single` theorem converts exact packed acceptance to search closure.

The final segment consumes 15 actions and has 17 unused units of fuel. This is valid: the frozen `advance` definition returns the full empty cursor immediately once the pending list is empty. Fuel exhaustion on nonempty pending is never used as acceptance. The earlier planning file's proposed final fuel 15 was an alternative bound; the actual candidate consistently uses 32 for every segment.

## Soundness boundary

The Lean generator and Python emitter produce untrusted literal data. They are absent from the proof import closure and contribute no proof axioms. The adapter's decision procedure compares all actual stored fields, and its proved soundness theorem restores the original decoder. The residual theorem retains every original child, its remaining depth, and the full certificate code. A wrong generated cursor makes a segment equality false; it does not create a proof. The source scan found no placeholder, custom axiom, native proof shortcut, unsafe declaration, or implementation override in the frozen proof closure and independent contract.

The verification runner was reviewed separately. It uses pinned source/runtime manifests, copies source bytes into a fresh source-only project, compiles strictly, replays each new module with the genuine independent checker, and requires exactly the named axiom reports with only the standard allowed axioms. Complete raw logs and resource failures are retained. The runner author reports adding the requested empty regular compilation streams gate before freezing the runner; the axiom audit has expected diagnostic stdout.

## Remaining acceptance gates

1. Strict fresh compilation of the frozen dependency closure, 21 candidate modules, and literal contract.
2. Separate genuine `leanchecker` replay of each new module and contract.
3. Fresh named axiom reports for every segment, final endpoints, relevant bridge theorems, and literal contracts.

This result covers only original row607. It does not assert completion of any other H3 row, the H3 assembly, the registered Erdős theorem, stock-checker acceptance, publication, or merge.
