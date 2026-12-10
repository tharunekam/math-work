# Isolated exact case zero diagnostic

This job measures the original predicate on the half-open range [0, 1). It does not assert any canonical registered target or any full finite range.

## Exact inputs

The workflow extracts only the needed members of the authenticated `native/projection-v2.tar.gz` archive (453447 bytes; SHA256 388364cd52fbc436fc59585ac662a1d40cd5d01b8bcf63c51024713d86221b7a). The Init-only ExactCore source is 244183 bytes, SHA256 ce625e61d87e9a9a12a8d2ec72b9b25a42de23d3872f47bba23492b67ac1ea16. Its source-binding manifest is SHA256 01821adfc7b75496cf25e0967f1034ba12898284125ee39cb8bc8aedf6743f44. Original source authorship and computational definitions are retained.

The newly generated theorem is:

```lean
import ExactCore
open E107ExactAccess
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem caseZero : E107Window e107DispatchCase 0 1 := by decide +kernel
#print axioms caseZero
```

The native module has different private identities from the canonical imports. A successful diagnostic establishes this explicitly recorded source-bound theorem, not acceptance of a registered child proof.

## Verification

The workflow verifies the complete official Lean 4.33.1 release size and SHA256 before extraction, then checks both executable hashes and the exact version/commit. It compiles ExactCore and independently replays it before compiling the singleton. The singleton then requires successful strict compilation, one exact named axiom report using only propext, Classical.choice, and Quot.sound, independent kernel replay, and unchanged source, object, core-dependency, and binary hashes. Commands use one thread, explicit binders, warnings as errors, and a 6000 MB Lean memory limit. Each proof phase has an 1800-second timeout. The job has a 75-minute bound to leave setup and core time around a possible 30-minute singleton compile and 30-minute replay; this is not a promise that either phase will succeed.

The archived runner contributes only its process, log, axiom, and artifact primitives. Its original run/main routines and memfd runtime metadata checks are not invoked for the regular official installation.

Every phase writes its raw log and wait4 timing/RSS record. The workflow preserves sources, objects, and receipts even after failure. A verified stdout attestation is emitted only after all corresponding gates pass. The result must still be examined before any proof credit is recorded.

## Motivation and status at creation

The earlier local [0, 256) range process was terminated by SIGKILL after 233.185 seconds with peak RSS 2616176 KiB; its cause was not conclusively established and no finite theorem was credited. This hosted singleton separates per-case feasibility from aggregation size on a machine with a larger memory allowance. It is deliberately one case, without changing the original Boolean predicate or overlapping the separately owned optimized checker.

At creation, source review passed but this diagnostic had not executed. Corrected canonical run 48451343753 remained in progress/queued. No full H2 proof or upstream filing is claimed.

## Reproduction

After installing the exact verified official release, run from the checked-out repository:

```sh
python3 -u verification/e107-reduced-9538/session-92ea/native-singleton.py --toolchain /absolute/path/to/lean-4.33.1-linux --results /absolute/path/to/fresh-results
```

The workflow is `.github/workflows/e107-singleton-92ea.yml`. It triggers only when that workflow or the diagnostic script changes; receipt updates do not retrigger the calculation.
