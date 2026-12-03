# Four prerequisite submission checks

This bounded workflow individually checks the four fixed R2 reductions required by the Green14 leaf accepted in run 47052755983. It uses the unchanged official checker at `5c70424381b568311d4737d36992f205aa83d756`; all eleven consumed checker/policy files and four canonical ancestors are Git-blob identical at `007c0c6f58b7dec5780920e44b0859e555e7fb6a`, as recorded in the unchanged equivalence receipt.

The driver imports helpers only after verifying the original successful leaf verifier's SHA256, then verifies the original request's SHA256 and its exact nine source inputs. The four candidate paths, source hashes, declaration names, targets and prerequisites are fixed in dependency order. No proof source is edited. The accepted leaf is not rerun.

A single exclusive lock spans dependency acquisition and all four checks. Each invocation uses normal filesystem staging and the official strict reduction options; no `OMA_*` override survives except the pinned Formal Conjectures directory. Original stdout, stderr, invocation metadata, per-reduction verdicts and axiom reports are preserved. Checker bytes, all source inputs, imported ancestors and runtime identities are rechecked after each invocation. A rejection or infrastructure fault stops the sequence, records the real status and leaves later reductions marked `not_run`.

The job is limited to 75 minutes, uses the same serialized concurrency group as the leaf workflow, and can only run from a push changing this request, driver, equivalence receipt or its own workflow on `research/math-fleet/w10`. Actions, Lean and the nine package revisions are pinned. As with the successful leaf job, the hashed installer downloads the current official elan manager; its actual version is logged.

The output artifact records actual verification only. Publishing and merging remain separate actions. The unavailable filing-order API is advisory under official `tools/oma.sh`; this checker makes no claim that the queue is empty or that an upstream merge occurred.
