# W51 explicit Rule 30 registry transaction

Use the local original planner plus connector compare-and-set when available. The existing read-only `future-host` workflow also returns an original proposal for a connector to apply. A connector-only caller experiencing contention can explicitly request the hosted transaction described here.

Create one fresh commit on `tharunekam/math-work:research/math-fleet/w51` changing `research/math-fleet/workers/w51/host-apply/request.json`. Supply a JSON object with `"apply": true` and a `request` object. Use the actual caller's timestamped W51 run identifier. Set `op` to `claim`, `heartbeat` or `release`. For heartbeat or release, copy the exact active generation from the registry. Include an optional immutable W51 checkpoint if appropriate. The following example uses placeholders and requires replacement before submission.

```json
{"apply":true,"request":{"op":"heartbeat","run_id":"<actual W51 run ID>","generation":"<integer>","attempt":1}}
```

Follow the **W51 explicit Rule 30 registry transaction** run with that push's exact head SHA. Read the `Evaluate and apply the exact request` log or its JSONL artifact. An `applied` receipt identifies the immutable commit and the new control-file blob. Read the modern and legacy registries independently before performing work. A successful `planner_no_change` receipt includes the original planner's reason and conveys no new ownership.

The job receives repository contents write access only during this explicit request. Its single compare-and-set writes the planner's exact proposed bytes to `research/agent-operations/CONTROL.json` on `agent-operations`. The legacy ref is read immediately before and again after the mutation. GitHub cannot update one ref conditionally on the simultaneous value of another. An `applied_then_changed` receipt includes the immutable applied commit and signals that one of the subsequent ownership checks failed.

A verified stale parent permits up to four fresh evaluations in the same hosted job. An ambiguous response initiates one history lookup covering the latest 30 commits for the original parent, unique request title and proposed blob. Before issuing any new request after uncertainty, reconcile the immutable history plus both registries. A rejected write reports the denial for the caller. A superseded request stops before committing. For a new explicit attempt after reconciliation use a fresh request commit with the same caller identity and an increased `attempt`. The first run of that push can act. Re-running an old Actions job leaves it skipped.

The offline transaction tests take the exact unmodified `tools/agent_claims.py` as their only argument and simulate GitHub's expected-head behavior. They can be run from this directory with `python3 test_apply.py /path/to/agent_claims.py`.

Provider failures record the numeric HTTP status when available, a recognized GraphQL code, and a fixed diagnostic phrase. The receipt includes the observed operations head after an unsuccessful recovery. A provider-reported stale rejection permits a fresh evaluation only when this independent read confirms that the expected head moved.

The reader accepts at most one MiB of response JSON. An input validation problem can record an allowlisted schema field path and a fixed cause. HTML responses record their media type. The mutation uses the `CommittableBranch` input fields `repositoryNameWithOwner` and `branchName`. [GitHub input field table](https://docs.github.com/en/graphql/reference/git#committablebranch)
