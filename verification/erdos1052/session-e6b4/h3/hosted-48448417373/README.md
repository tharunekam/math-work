# Registered H3: hosted runner interruption and split recovery

[Run 48448417373, job 148818050368](https://github.com/tharunekam/math-work/actions/runs/48448417373/job/148818050368) ended with a runner shutdown signal and exit 143. **No final stock verdict was observed.** The job did not reach the 240-minute ceiling. There is no explicit out-of-memory, stock timeout, or theorem diagnostic in the returned job log; the cause of shutdown and internal stock subphase are unknown.

At 01:58:09 UTC the exact candidate binding passed. Both focused prime-case named audits reported only propext, Classical.choice and Quot.sound. All nine full canonical ancestors matched and built. Lake completed 8,996 jobs at 02:04:05 UTC and its no-build check confirmed all were up to date at 02:04:09 UTC. Compiler warnings from prior reductions are preserved. The unchanged stock gate then began; the shutdown followed 203.234 seconds later at 02:07:33 UTC. Artifact upload was skipped and the returned artifact list is empty. No guarded solution, checked commit receipt or native payload is inferred from the log. This is distinct from a failed proof.

## Evidence

- `job.json` records job status, artifact response, selected log markers and ordered Git blob IDs. Concatenate job.log.part-0 through job.log.part-3 verbatim for the complete decoded log as received, including its initial Unicode BOM. No tokens are supplied; GitHub's credential fields were masked before receipt.
- `canonical-16.json` records a separate native Git byte baseline for the 7 checker/catalog inputs and 9 canonical ancestors at 679604ac. All 16 were recomputed again from exact canonical Git files before activating the follow-up. This is not a recovered upload from the interrupted runner.
- `preflight.json` records actual static checks, live sampler checks, tar fixture verification and changed-inventory rejection. The archive fixture used the 16 real canonical inputs with a simulated binding, not a Lean run.

## Follow-up job design

The existing workflow is split into sequential preparation, setup upload, and stock steps on one runner. Setup archives an explicit inventory of real source and native files, including hidden Lake paths inside a plain tar. It rereads the archive and checks all payload hashes before upload. Setup is a separate artifact; it cannot establish stock acceptance. The stock step reruns the no-build gate, rechecks fixed pins and full inventories against the original manifest, and verifies archive and manifest hashes. It then invokes the unchanged stock gate with exactly the same command and verdict/axiom assertions. The original 60/1200/1800-second stock budgets, statement guard, thread settings and proof bytes remain intact.

A read-only 30-second sampler writes resource observations to the Actions log and to a separate JSON-lines file, without process arguments or environment contents. Check telemetry availability in the actual log. The sampler does not change the checker result. A shutdown can still prevent the final upload. Review the final job, exact final artifact, exit status, guard and named axiom report before asserting any acceptance. The earlier authentication checklist applies to the stock result; the split preparation artifact now additionally retains the source and native bytes for independent comparison.

This continuation preserves the original forest, verifier, bridge and repair authors. It claims no upstream filing, root result or uniform parent bound.
