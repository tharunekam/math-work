# Independent review of the failed-checker observer

**PASS, source and workflow review only.** Reviewer: `/root/local_toolchain`.
No Lean source, verifier, packet, live workflow, or shared compilation output
was modified. No original checker or probe was rerun for this review.

The reviewed files are under
`cleanup/failed143-checker-refresh-20261204/observability/`.

| Artifact | SHA-256 |
| --- | --- |
| `observe_verifier.py` | `a7af414c5c6453fbdc68676788e7ed29d0a6f61a56cb71b1157eb863923c4bb4` |
| `failed-jobs.workflow.patch` | `060c2c74c86f76b83b0eb9a7897beb010ea08bfa33cdf3f17c7578e913d07a86` |
| `failed-jobs.workflow.yml` | `72aaee8b10fc198c989c8c38bc376dcb816f1562d5a6730c9cb05da7acd74f88` |
| `LOCAL_OBSERVER_CHECKS.json` | `2d2cb77c813a0f4d375da601d2e51c50f790d0c2726257cf9f5800f8e43ac524` |
| Unmodified live workflow at review | `d24f47b40f3bea6620f31b3e5a58639b374410f904568b48560626e7bf83a19c` |
| Both PR176278 and PR176270 verifier bytes | `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4` |

`git apply --check` accepted the proposed patch with exit 0 against the
reviewed live workflow. It was a check only; no patch was applied.

## Findings

The wrapper passes the verifier's exact argument vector to `Popen`, with
inherited environment, working directory, stdout, and stderr. It neither
parses nor rewrites the official result or raw child log files. Its own
console messages have a separate observer prefix. The optional observer
log is rejected if it resolves within the verifier's results directory,
and the workflow places it under `RUNNER_TEMP` while the verifier runs.
The existing post-step subsequently copies it into the artifact directory.

Normal nonzero exit codes pass through. If the child terminates by signal,
the wrapper restores that signal's default disposition and sends it to
itself. SIGTERM and SIGINT received by the wrapper are forwarded to its
immediate verifier child. This does not introduce a new process session or
change the verifier's existing subprocess/session policy. The code does
not substitute an observer finding for the original acceptance verdict.

The phase labels are explicitly inferred from file existence. I checked
the unchanged verifier's `invoke`: it opens stdout/stderr files before
launching a phase and writes its invocation record after that phase
returns. Thus the observed started/returned distinctions match the
driver's actual file-writing order. These labels are observations rather
than proof that a running phase succeeded.

Process metrics use `/proc/*/stat`, parent relationships, and bounded
process-name/RSS/CPU records. The code does not read process command lines
or environments. The parsed Linux stat indices for PPID, CPU time, start
time, and RSS are correct. Memory and disk readings are diagnostic only.

Only five named log tails are relayed. Each read is capped at 1,200 bytes;
when the cap starts mid-file, the potentially truncated first line is
discarded before URL/auth-pattern redaction. Redaction applies only to the
copied tail. The original bytes remain untouched. The author's preserved
probe report records exits 0 and 7, SIGTERM, truncated-tail redaction, and
raw-byte preservation; this review checked the implementation and those
reported results without independently rerunning the probes.

The proposed matrix contains only PR176278 and PR176270. The third job is
not silently included in the retry. The official checker, request packets,
and both verifier source hashes remain unchanged. No correctness defect
was found in the proposed instrumentation. This review is not a claim
that either upstream theorem or retry has passed the official checker.
