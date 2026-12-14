# Hosted workflow review

Session: `sess-20261214-0600-3beb`; reviewer: `/root/audit_prs`.
Reviewed source: [prepared-workflow.yml at 92c657117a1289be53f24598e011b0f74abf0717](https://github.com/tharunekam/math-work/blob/92c657117a1289be53f24598e011b0f74abf0717/verification/erdos1052/session-3beb/rows631-634-640/recovery/prepared-workflow.yml), Git blob `0d5ac091bacfbccc8c13f03f98e7afad41c0634e`.

**Verdict: no blocking issue found in the prepared YAML. This is a static workflow review, conditional on the separately reviewed runner and finalized exact source inputs. No workflow was launched and no proof gate is declared passed.**

## Controls and immutable inputs

The workflow is scoped to `tharunekam/math-work`, the shared Erdős 1052 branch, and its own eventual workflow/request paths. Its current location is inert. Checkout and artifact actions are pinned to full commit identifiers. Repository contents permissions are read-only and checkout does not persist credentials.

The controls checkout uses the triggering GitHub commit and checks its actual HEAD. The request must have the exact READY state, session identifier, row list, and resource-limit dictionary. Its source revision must be 40 lowercase hexadecimal characters, and the verifier bytes must match the request's SHA-256. The proof checkout uses that immutable source revision and checks its actual HEAD before running the verifier.

The official Lean 4.33.1 archive and both `lean` and `leanchecker` binaries are checked against fixed SHA-256 values. The archive URL is the versioned official Lean release URL. The archive download's bounded network retries do not retry any Lean proof or kernel check.

## Execution and failure propagation

Rows 631, 634, and 640 run as separate Ubuntu 24.04 matrix jobs. Matrix fail-fast is disabled, so a failure in one row does not prevent the other independently useful row evidence. The concurrency group does not cancel a running verification. Every shell gate uses `set -euo pipefail`; the verifier is not wrapped in `|| true` or a continue-on-error setting. Each job has a 60-minute outer limit.

The per-proof 300-second, 3500-MiB, one-thread limits are authenticated in the request but must actually be enforced by `run_checks.py`. This YAML review cannot substitute for that implementation check.

## Evidence retention

The artifact step has `if: always()`, names artifacts using the row, workflow run ID, and run attempt, and retains them for 90 days. It uploads both `setup/` and `results/`. The setup request, runtime log, runtime exit marker, and Lean version are recorded.

The runner must place its exact verifier source, input proof sources, generated objects, full command receipts, output streams, source/object bindings, import-coverage report, and final verdict under `results/`. Without that implementation behavior the artifact step's title alone would not establish complete evidence.

A platform outage or job-level interruption may still prevent artifact upload. A missing artifact or incomplete result remains unverified; it cannot be treated as acceptance.

## Activation conditions

Before moving this YAML to its live workflow path:

1. Finish and review the exact recovery runner.
2. Integrate and hash-check all 23 proof modules for each row, including the five separately restored row640 source files.
3. Bind the final immutable proof commit and verifier SHA-256 in a READY request.
4. Publish the final workflow and request together, avoiding an unnecessary run against an unfinished request.
5. Accept a row only after its actual CI job, strict compilation, complete replay graph, explicit original types, allowed axioms, and hash-binding gates all succeed.

The prepared YAML does not alter theorem targets or proof sources and does not make a claim about completion of H3 or Erdős 1052.
