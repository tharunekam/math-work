# Final implementation review: hosted exact-row verifier

Reviewer: `/root/audit_prs`, session `sess-20261214-0600-3beb`.

**Static-review verdict: no remaining blocking implementation issue found. The reviewed runner is suitable for the planned native CI checks. This is not a Lean execution result or proof-acceptance receipt. Python syntax compilation and every actual verification phase still have to succeed.**

## Reviewed revisions and resolved finding

The final reviewed implementation is
[`run_checks.py` at d4fa0437ddb29c8c6a49edfab53d7f8c3efb1f0a](https://github.com/tharunekam/math-work/blob/d4fa0437ddb29c8c6a49edfab53d7f8c3efb1f0a/verification/erdos1052/session-3beb/rows631-634-640/recovery/run_checks.py),
Git blob `018cf694a266791a38bf4b84019feef5eeed68ba`.

I read the complete preceding implementation at
[`4f44451a130f32271fc67e839dd3328a306a0039`](https://github.com/tharunekam/math-work/blob/4f44451a130f32271fc67e839dd3328a306a0039/verification/erdos1052/session-3beb/rows631-634-640/recovery/run_checks.py),
blob `60286e177404b1db6109c2409312bbfa02009eca`, and then compared the complete final source against it.

The only blocking finding was evidence packaging: the initial implementation retained source hashes, objects, and receipts but left most proof inputs and the checker script outside the workflow's uploaded directories. The final revision fixes this by copying every bound input into `results/source-snapshot/`, immediately checking each copy against the immutable expected hash, and rechecking all copies after execution. It also preserves the executing script as `results/verifier-source.py` and verifies the script and its copy before and after the run. The patch additionally removes an inherited `LEAN_SYSROOT` setting. It changes no Lean source, theorem target, proof method, replay phase, axiom policy, or resource limit.

The separately reviewed prepared workflow is pinned at
[`92c657117a1289be53f24598e011b0f74abf0717`](https://github.com/tharunekam/math-work/blob/92c657117a1289be53f24598e011b0f74abf0717/verification/erdos1052/session-3beb/rows631-634-640/recovery/prepared-workflow.yml).
The parent designated complete proof input commit
`cb49e161e705c0b09f3469d4926cce9bd39c7740` for the finalized request. The runner requires the requested immutable source revision to equal the actual checkout HEAD.

## Source and tool identities

The implementation hardcodes the independently reviewed construction-audit SHA-256, all three foundation/adapter source hashes, each original row's source SHA-256 and Git blob, and each explicit contract guard's SHA-256. The row-module hashes come from that byte-pinned construction audit. Thus two mutable, mutually agreeing manifests are not the sole authority for the accepted sources.

The original contract files are checked against both their SHA-256 and Git blob. The exact 23-module row set is enforced, including Data, Initial, Assembly, and all 20 numbered segments. Every row input must have the expected row directory prefix.

The official SDK archive size and SHA-256, both executable hashes, and Lean version/commit are checked. The workflow extracts that byte-verified official archive into the designated SDK directory. The runner inventories relevant SDK objects, shared libraries, and binaries before proof work and checks that inventory again afterward. The SDK provenance therefore relies on the reviewed workflow's verified archive extraction as well as the runner's immutability checks.

Inherited Lean path/options variables are cleared or replaced. The command uses the pinned absolute executable path, a fresh project object directory, `LEAN_NUM_THREADS=1`, and compiler `-j1`.

## Complete import-graph replay

The graph reader removes nested comments and strings before reading static import commands. Every imported project module must belong to the explicitly bound module set. Only the original PureNumericDefault root may import external `Init` / `Init.*` modules.

A traversal starting at the exact row Assembly must visit every one of the 26 project modules, with no cycle or omitted module, and must start with PureNumericDefault. The explicit guard must import only that Assembly.

The implementation then performs, in dependency order:

1. Strict compilation of the unchanged original foundation under its required module name.
2. A fresh replay of that root, covering its imported Init environment.
3. Strict compilation followed immediately by ordinary replay of Composition, Adapter, Data, Initial, all 20 segments, and Assembly.
4. Compilation of the exact explicit type/axiom guard, followed by replay of that guard module too.

This is 26 project modules plus a separately checked guard module. The final gate requires exactly 27 sealed objects. Including the version command, the fixed successful execution path contains 55 stage commands. No import layer is accepted merely because Assembly was replayed.

This interpretation was checked against
[LeanChecker at the exact SDK commit](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean).
The complete partition replays all required declarations while retaining the original 300-second command budget. It must be described as partitioned replay of a frozen import graph, not as a successful single full-fresh Assembly command.

## Object sealing and source preservation

Before every command the current project object tree must equal the sealed tree. After each compilation, only the one expected new object may have appeared; all previously sealed objects must still match. Unexpected project object sidecars are rejected, including `.olean.server` and `.olean.private`. This matters because the stock checker can load additional module-data parts when they exist.

The copied foundation and guard sources are byte-checked, and all original source files and preserved source snapshots are checked again after the proof phases. The source checkout HEAD must also remain unchanged. The generated object tree and SDK inventory receive final checks before PASS is written.

New hosted objects receive new hashes and new command receipts. Prior local compilation receipts are not reused to attest to newly generated object bytes.

## Original types and allowed axioms

The guards are fixed independently reviewed Lean files. They disable implicit auto-binders, use root-qualified canonical constants and explicit `@` applications, and state the three original row propositions without adding assumptions.

The parser requires exactly the expected position, accepted, and closed theorem names in the expected order. It strips only a terminal universe-instantiation suffix using the final anchored pattern. It then permits only `propext`, `Classical.choice`, and `Quot.sound`. Missing, extra, renamed, or non-whitelisted reports fail.

The earlier pp.all universe-suffix parsing issue is resolved without changing any successful Lean output, proposition, or proof. The new guard is itself compiled into an object and replayed after parsing its output.

## Bounded execution and honest failures

Each stage has an exclusive reservation and new stdout, stderr, and receipt files. The whole output directory must be new. The implementation contains no automatic proof retry.

The monitor samples both the direct process and its descendant process tree. It enforces the fixed 3500-MiB RSS threshold and 300-second deadline. A running process group is terminated in cleanup after a watchdog stop or monitoring exception, with a bounded termination grace period followed by a kill if required.

Acceptance of a stage requires exit code zero and no recorded stop cause. Nonempty stderr is rejected; strict proof-source compilation additionally requires empty stdout. Launch failures, exceptions, timeouts, memory stops, signals, or missing outputs cannot pass the stage.

An externally killed child can correctly yield exit code -9 with no watchdog stop cause. The code preserves that distinction rather than assigning an unsupported explanation. The top-level handler records FAIL and returns nonzero on a gate exception. It fixes the old one-off resume script's process-exit defect.

PASS is assigned only after all required stages, exact types, allowed axioms, import coverage, object count, source identities, copied sources, SDK identities, and final receipt statuses have passed. A partial artifact or interrupted execution remains incomplete.

## Evidence and remaining native validation

The corrected artifact tree contains the actual bound input bytes, the executing verifier source, all newly generated project objects, source/object/SDK/import manifests, axiom output, exact command receipts, full stdout/stderr streams, and the final result. Text-export chunks include full-file digests and explicit chunk indices/counts for reconstructible small evidence streams. SDK inventory is retained in the artifact and bound by its digest in the final result.

The workflow must use the final runner bytes and their exact SHA-256 in its READY request. Its Python syntax check precedes the runner invocation. Native execution was unavailable during this review, so I have not claimed that Python compilation, fresh-core replay, or any of the three hosted row gates has already passed.

Acceptance after launch requires both a successful actual job and the complete, source-bound PASS evidence for that row. A proof report is also distinct from independently retrieving and authenticating its uploaded artifact ZIP. The runner explicitly records that distinction.

These are original finite packet components. Neither this source review nor three eventual row successes alone establishes completion of H3 or Erdős 1052.
