# Repaired five-file verification

Session `sess-20261210-0026-92ea`.

## Exact source changes

The input archive and delivery manifest remain frozen at the original packet: archive SHA-256 `d0b6ab72772237ad36d317c66585bd29e36d1a6b6b30b8f4e97c5c8d5b518ba0`. Staging verifies that archive and every original member hash before changing anything.

For each of the four proof files, staging requires exactly one original private-name header and replaces its three qualified aliases with the short aliases used by the proof bodies:

```lean
open private E107Window e107DispatchCase e107WindowJoin from OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
```

No other proof bytes change. All 31 original kernel decision blocks, numerical data, four hypothesis types, and reducer remain unchanged. The reducer SHA-256 remains `96fdc77d56b8152eb3e296fbe0f9ed2e00df4024b5dc898dc4f02233053fcb07`.

The repaired staged hashes are recorded separately from the original archive member hashes in `inputs.json`. The exact five repaired sources are uploaded under `results/sources`. The unchanged canonical static linter runs on all five files before the clean verification commit. The original canonical checker files and pins remain unchanged.

The updated builder emits these same short headers. If the frozen archive is replaced with an already repaired archive later, remove or version the staging repair deliberately: its exact-one-header assertion prevents silent double transformation.

## Independent replay path

The native copy lives directly under the Formal Conjectures root. Putting that root first in LEAN_PATH makes Lean choose its OMAReductions source directory instead of the compiled OMAReductions directory. The replay now uses the complete Lake object search path first, then the root containing the native copy.

The exact pinned Lean path resolver and Batteries OpenPrivate implementation were read to confirm these two diagnoses. These are source/header and replay-path repairs; the acceptance, target, axiom, source-digest, and independent-kernel gates remain in place.

Compact authenticated job-log attestations are printed only after the stock acceptance/axiom gates, and separately after successful independent kernel replay. They include the exact source hash, target, named axioms, version and object identity so audit can continue when local ZIP inspection is unavailable.

## Original hosted results

Run [48442766861](https://github.com/tharunekam/math-work/actions/runs/48442766861), source/harness `e9704ef17f36951597d636d04532795f58305993`:

- Group 0: canonical checker exit 0 in 316.215 seconds; strict native compiler exit 0 in 23.777 seconds; independent checker exit 1 in 1.519 seconds because the source directory shadowed a compiled parent object. Reaching native compilation also establishes that the existing harness had already checked accepted verdict, exact parent H2 target, and a unique final-theorem axiom report within the allowed set. The precise axiom subset still requires the artifact or a new printed attestation.
- Group 4: static lint passed, imported reducer/prerequisites built in 287.05 seconds, then the leaf failed name resolution in 4.42 seconds. The original qualified aliases did not expose the short names used by the body. The checker rejected the resulting compiler errors; native and independent replay were not reached.
- The other original leaves share that header and should not be treated as verified.

The raw group 0 and group 4 job logs are retained here. Artifact 16355273965 is 7,003 bytes with GitHub-reported SHA-256 `db7cfc61b2698828e95a82872b710b9aa3821d3582cfa9216b39a430a4005859`; its ZIP bytes could not be independently inspected after the executor went offline. Artifact 16353254954 is 4,736 bytes with SHA-256 `3f10a7d03d2902b409e3376db1e938d8c8a845d8f107a72dab52e7a7d0df5832`; the earlier read-only artifact audit confirmed its rejected verdict.

The registered reduction has stock acceptance, but the full registered H2 and all four numerical children remain unproved by this session.

## Local numerical evidence

The repaired Init-only core passed strict Lean 4.33.1 compilation and independent replay, as recorded in the earlier native checkpoint.

Its first 256-case range process was externally killed (exit -9), after 233.185 seconds with a recorded peak RSS of 2,616,176 KiB. Its log was empty and the runner timeout was not reached. This records a failed run, not a mathematical refutation or a proven diagnosis of the termination cause. No finite range proof is credited.

A single-case diagnostic was started, but its result was lost when the executor disconnected; it has no accepted receipt.

The smaller-leaf generator supports leaf sizes 1, 2, 4, and 8 while retaining the four registered hypothesis types. It is a proposed experiment, not a verified source packet. Its generated files need their own manifest checks, canonical lint, compiler runs and independent replay. The original source-bound runner must reject their new hashes rather than relabel them as the original 31 leaves.

## Coordination and remaining gates

The executor repeatedly lost its workspace and is currently offline. This repair is prepared from immutable Git blobs and decoded authenticated workflow logs. Any publication during that outage must use a freshly read remote head, conditional non-force update, and readback; a local pull/rebase cannot be claimed while the CLI is unavailable. Other owners' files and commits must be preserved.

The next hosted run must accept all five exact repaired files and pass independent replay. Before any upstream filing, refresh current upstream main and the official earliest-filing feed, create a clean submission branch with only the five verified Lean files, and recheck that branch. Fresh GitHub checks at 01:39:46 UTC found neither the exact H2 proof nor its R1 reducer on upstream `37ab88f7aa44965623981091ad5807d312b07cba`; the official feed refresh was blocked, so that is not complete publication clearance.

Original geometric/certificate authorship is preserved. This work does not change the separately owned selected-clause/trie optimization.
