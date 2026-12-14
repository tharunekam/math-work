# E1052 isolated recovery verifier

Session: **sess-20261214-0600-3beb**. Owner: **/root/lean_setup**.

The local executor disappeared during the independent fresh replay of row631. This directory preserves the last observed facts and a checker that can rebuild a complete, independently checked dependency closure on an isolated Linux worker. No Lean proof source or shared ownership ledger is changed here.

## Invocation

The output directory must not already exist. Each matrix worker checks one row.

    python run_checks.py \
      --source-checkout /absolute/path/to/pinned/source \
      --source-commit cb49e161e705c0b09f3469d4926cce9bd39c7740 \
      --row 631 \
      --sdk /absolute/path/to/lean-4.33.1-linux \
      --sdk-archive /absolute/path/to/lean-4.33.1-linux.tar.zst \
      --output /absolute/path/to/new/evidence-directory \
      --emit-text-evidence

Rows 634 and 640 use the same invocation with the corresponding row number. The checker requires that Git HEAD equal the supplied immutable source commit. It also verifies the independently reviewed input hashes, including every proof source, the original ordinary-cell contract, the unchanged numeric foundation and adapters, and the canonical explicit-contract guard.

The Lean toolchain is exactly 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The official Linux archive must be 570405234 bytes with SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235. Both executable hashes are pinned separately. The workflow must extract that verified archive into the SDK directory before invoking this script. The runner clears inherited LEAN_SYSROOT, LEAN_PATH, and LEAN_SRC_PATH before each Lean process, and uses only the new generated module tree plus the pinned SDK search path.

## Required gates

The checker copies the original numeric foundation into a fresh output module tree and compiles it with one thread, a 3500 MiB Lean heap budget, and warnings treated as errors. It then runs the actual leanchecker executable with --fresh on PureNumericDefault. This replays all of that module's constants and its complete Init import closure into an empty environment.

Next it compiles and replays each of the remaining 25 project modules in dependency order: Composition, Adapter, and all 23 modules for the selected row. Each replay names exactly one module. The source import graph must be closed over the complete required project-module set. Every imported project dependency has passed before an importing module is replayed.

Finally, it compiles the independently prepared canonical contract guard, checks the three exact named axiom reports, and replays that guard's declarations as an additional module. The guard assigns the original fully qualified position, accepted, and closed theorems to their original propositions with autoImplicit and relaxedAutoImplicit disabled, then prints the fully expanded types. Only propext, Classical.choice, and Quot.sound are allowed. Universe annotations are removed only from a terminal .{...} suffix in printed axiom names.

There are 26 project modules including the fresh foundation, plus the explicit contract module. The accepted object set therefore contains 27 modules. The complete frozen project object tree is checked before every process and after every compile/replay. Unexpected project .olean.server or .olean.private files are rejected. All SDK object parts and runtime executables/shared libraries are hashed before and after the entire check; the official archive hash also binds toolchain provenance.

The partition uses the semantics of LeanChecker at the exact pinned Lean source commit:
https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean

Ordinary mode replays each target's new declarations into its imported environment. Complete coverage requires every imported project module to pass its own replay against the same immutable objects. The --fresh root is essential; the earlier standalone foundation replay cannot replace it.

## Resource limits and failure semantics

Every actual Lean or leanchecker process is serialized and watched directly, without an intervening shell. It has a 300-second watchdog and a 3500 MiB ceiling on sampled process-tree RSS. The receipt records root-process RSS and process-tree RSS separately. Timeout, RSS stop, signal termination, launch failure, monitoring failure, nonzero exit, diagnostics, missing input, changed objects, or an incomplete import closure prevents PASS.

There is no automatic retry, no resource-budget increase, and no reuse of an old output directory. Both exit_code == 0 and stopped_by is None are necessary for every stage. The wrapper exits nonzero whenever the final gate fails. Cancellation is handled as a failed, preserved execution when the operating system allows the Python process to run its handler; an uncatchable host kill leaves an incomplete result, never a successful one.

## Evidence

The output contains final-result.json, input-manifest.json, imports.json, sdk-objects.json, generated-objects.json, axioms.json, and exact stage reservation/receipt JSON plus raw stdout and stderr. Every bound input is copied byte-for-byte under source-snapshot/ with its original relative path, and the exact executing checker is saved as verifier-source.py. Both original and copied source hashes are checked before and after execution. The output build directory also contains freshly produced source copies and .olean objects. Upload the complete directory as a GitHub artifact even on failure.

Every completed stage prints an E1052_STAGE JSON record, and completion prints E1052_RESULT. With --emit-text-evidence, JSON and text evidence is also emitted as E1052_TEXT records using ordered base64 chunks of 6144 raw bytes. Concatenating the chunk values in order reconstructs a file's base64; each file includes its byte count and SHA256. No native executable or .olean bytes are printed. The SDK object inventory remains complete in the artifact but is omitted from these text chunks to keep job logs reasonable; its byte count and SHA256 remain in final-result.json.

A job log, an artifact API digest, or an inaccessible ZIP does not itself establish that the ZIP was independently downloaded and verified. Keep execution acceptance, log reconstruction, and artifact retrieval claims separate.

## Known outage facts and current validation status

last-known-outage.json records row631's observed signal-9 termination and explicitly states that the inaccessible raw local receipt file was not recovered. The watchdog recorded neither a timeout nor an RSS stop. No cause is inferred from the subsequent executor outage.

This recovery checker was prepared while the local executor was offline. It has not been executed in that environment. Independent source review and the actual isolated CI execution remain required before accepting any recovery result. The proof sources and signatures are unchanged.
