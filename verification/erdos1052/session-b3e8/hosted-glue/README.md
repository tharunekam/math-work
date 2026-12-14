# Conditional E1052 H3 assembly: hosted verification package

Session: `sess-20261214-0606-b3e8`. This is a local workflow draft. No workflow has been pushed or dispatched by its author, and there is no hosted success receipt yet.

## Exact files to publish

| Local path within this directory | Repository destination |
| --- | --- |
| `e1052-h3-assembly-b3e8.yml` | `.github/workflows/e1052-h3-assembly-b3e8.yml` |
| `check.py` | `verification/erdos1052/session-b3e8/hosted-glue/check.py` |
| `manifest.json` | `verification/erdos1052/session-b3e8/hosted-glue/manifest.json` |
| `DependencyAuditB3e8.lean` | `verification/erdos1052/session-b3e8/hosted-glue/DependencyAuditB3e8.lean` |
| `sources/` (five Lean files) | `verification/erdos1052/session-b3e8/hosted-glue/sources/` |

The `publish/` subdirectory mirrors exactly these destinations for a direct copy. Do not publish the `current-*` reference files, this local review, or the duplicate top-level guard file as part of the package.

The workflow runs only on pushes to `swarm/problem-Erdos1052.erdos_1052` that change one of the nine exact owned paths listed in its trigger. It has no `workflow_dispatch` trigger and does not react to ledger-only commits. It requests only `contents: read`; its unique concurrency group does not cancel a running check.

## What is checked

The driver authenticates the event commit, every module's bytes, the original prefix at `9065dd28374e9b0cb7c9455c510a7a0b0852a76c`, all nine upstream reduction blobs, and the current stock checker reference blobs at upstream `c73ac2880df97f53198524ada47b44565d33a98e`. It compares the semantic suffix byte for byte with the inherited prefix and independently confirms that the exact original tables still contain 849 ordinary rows and 73 six-hole rows.

The toolchain is pinned to Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) from its SHA256-verified release archive, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All additional package revisions must match the pinned FC lockfile. The workflow builds the nine reductions from their unchanged source, using the same historical-library implicit-variable settings as current `tools/check.sh`, then requires Lake's no-build check to succeed.

The five modules compile synchronously with warnings treated as errors, in this order:

1. `PureNumericDefault`: the already locally verified numeric definitions and proof-only adaptations, unchanged.
2. `IndexedRowsB3e8`: the already locally verified complete-table composition lemmas, unchanged.
3. `SemanticRowsTypeGuardB3e8`: the already locally verified expanded row-coverage contract, unchanged.
4. `H3SemanticTailB3e8`: the exact inherited mathematical tail, with its reviewed imports.
5. `H3GlueTypeGuardB3e8`: a new explicitly conditional theorem taking both complete row blocks and returning the canonical H3 type.

Each module must also pass `leanchecker -v`. The driver checks all 14 named axiom reports by exact file position, accepts only `propext`, `Classical.choice`, and `Quot.sound`, and preserves the full raw output. It produces `conditional-glue.json` only after every required compile and kernel replay succeeds.

## Receipt scope and limitations

This package establishes the composition from all original row premises to the exact canonical H3 proposition. It supplies **zero concrete row closures**. It does not declare `OMA.solution`, run the stock submission checker, or claim a complete H3 proof. All 922 original mode-row obligations remain in the assumptions.

Local draft validation parses the Python and YAML, checks trigger/path/pin consistency, authenticates all source hashes, checks the semantic suffix, and counts the original tables. The full semantic tail and new full glue guard still require the hosted exact-toolchain compile. The optional Lean dependency tool also has not been compiled locally because the trimmed runtime lacks the full Lean private data it needs.

## Artifacts and optional dependency audit

`h3-glue-b3e8-input-<run>-<attempt>` records the authenticated input package before the canonical build. `h3-glue-b3e8-result-<run>-<attempt>` records all required command lines, working directories, actual exit codes, elapsed time, resource usage, stdout, stderr, source and native object hashes, canonical source files, and the nine canonical native modules. The result artifact is uploaded even on failure; acceptance requires the explicit successful `conditional-glue.json` and its bound commands, not merely an artifact's existence.

After the result artifact has been uploaded, the optional dependency tool walks types and theorem/definition bodies from the actual checked Lean environment. It reports transitive names and relevant direct edges separately for eight roots, including `registered_of_rows`, numeric `single`/`verify`/`finish`, `assemble`, `RowsClosed`, and the semantic bridges. Missing declarations cause an explicit tooling failure. The optional step cannot turn a failed proof check into success and cannot delay the initial proof artifact. It performs no pruning. Its output is a separate `h3-glue-b3e8-dependencies-<run>-<attempt>` artifact.

The dependency tool mirrors Lean 4.33.1's own `src/Lean/Util/CollectAxioms.lean` traversal of `env.checked.get`, including types, opaque theorem values, and inductive constructors. Any future pruning must be reviewed and fully recompiled; this graph alone is not a proof that source declarations can be removed.
