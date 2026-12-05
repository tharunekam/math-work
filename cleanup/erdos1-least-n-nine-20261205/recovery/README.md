# Checkpointed verification of the nine-element proof

The original run compiles 84 reductions, 148 accepted community leaves and the exact root. Its artifact contains the log streams and root source. Its workflow does not export the compiled Lean modules. Successful original verification settles the kernel check. [Original run](https://github.com/tharunekam/math-work/actions/runs/47497949277)

## Conditional launch

The active w60 worker or its existing recovery automation reads the latest original run and job. Only a completed failure or timeout of the `replay` job on original worker commit `e631f9e6f75ea86b9aed6afcdabb597fed161d9f` qualifies. On that observation, create `cleanup/erdos1-least-n-nine-20261205/recovery/launch-47497949277.json` exactly once on `research/math-fleet/w60`, recording the actual run/job IDs, conclusions and finish time. Use the existing marker or recovery run on a retry. The separately named workflow independently checks GitHub's latest attempt and actual conclusions before it permits any Lean job to start. The workflow has its own concurrency group.

## Checkpoints and completion

One job verifies the original source manifest, then compiles the shared reductions and conditional theorem. Twelve independent shards compile the leaves. Each successful leaf carries its original Git blob, generated and guarded source hashes, compiled-module hashes, exact command, native checker output and axiom list. A shard that fails or reaches its step timeout can upload its completed leaf modules before its longer job deadline. Rerun failed jobs in the same recovery run to validate and reuse its completed artifacts. A lost runner can only reuse artifacts already uploaded. Retention is fourteen days.

The final job validates all 148 leaf checkpoints and the 84 reductions, recompiles the exact unconditional root with original source signatures, and audits its axioms. It also examines the kernel theorem body for all 232 named direct proof dependencies. The final artifact includes the compiled root, sources and a machine-readable receipt. The original workflow's text logs cannot supply missing compiled modules for this final import.

The original reduction belongs to @luciusacarr. The recorded direct child contributions belong to @OrangeHeadz and @aliuyar1234. The canonical manifest preserves each community source blob. [Existing credit issue](https://github.com/lefttosolve2/open-math-agents/issues/190385)
