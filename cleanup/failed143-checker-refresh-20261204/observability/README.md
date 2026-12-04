# Diagnostic observer for the failed hosted jobs

The first matrix attempt on commit `499faa04b7b47f5a642f95dda543efcea60c1124` lost two separate runners. PR176270's verifier step ended after 765 seconds and PR176278's after 917 seconds, each with the runner's shutdown-signal annotation and exit143. Both artifact-upload steps were skipped. These observations do not identify a Lean failure, an out-of-memory event, a cancellation actor, or the verifier's exact inner phase. PR133246 was still running when this draft was prepared.

`observe_verifier.py` launches the existing verifier as an unchanged subprocess. It does not edit the verifier, checker, proof inputs, request, package pins, acceptance conditions, or timeouts. It inherits the child's normal stdout/stderr and propagates the actual child exit code or termination signal.

Every 30 seconds, the proposed workflow prints a bounded snapshot of newly created or changed receipt files, the phase suggested by those files, relevant process IDs/names/CPU/RSS, and system memory/disk totals. It never reads or prints environment values or process command lines. Up to 1,200 bytes from each changed selected subprocess log are relayed; the relay copy redacts URLs, authentication headers, and credential-looking assignments. A partial first line is omitted when the byte bound cuts through a line. Original log bytes are never edited.

The observer writes its own JSONL log outside the driver's results directory. It therefore does not pre-create that directory, which the unchanged driver requires to be fresh. After an ordinary driver exit, the existing artifact-preservation step copies the observer log into the receipt and computes its normal checksum inventory. If the runner is terminated, already printed snapshots remain in the job log even when artifact upload cannot run.

`LOCAL_OBSERVER_CHECKS.json` records bounded local probes: normal driver exits0 and7 remain0 and7; SIGTERM remains a signal termination; the observer does not create the driver's results directory; and sensitive-looking text is absent from relayed tails while the raw child log remains byte-identical. No Lean or official checker was executed during these probes.

## Proposed workflow change

`failed-jobs.workflow.yml` is the complete proposed replacement and `failed-jobs.workflow.patch` is its exact diff against the currently launched workflow. The actual `.github/workflows/failed143-checker-refresh.yml` was not changed by this preparer. The proposed matrix contains only the two observed failed PRs,176278 and176270. It excludes the still-running PR133246.

The parent will review the observer, wait for the remaining job's outcome, and decide whether one diagnostic retry is justified. No retry has been launched by this preparer. This instrumentation supplies missing operational evidence; it does not replace the unchanged official acceptance gate or authorize a submission-head update.
