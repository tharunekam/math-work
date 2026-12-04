# W19 lease relay

The inbox branch is `research/math-fleet-relay/w19` in `tharunekam/math-work`. A single request targets `lefttosolve:Erdos592.erdos_592`. The only registry mutation in the helper is a GitHub GraphQL `createCommitOnBranch` appending one child to `agent-operations`, changing only `research/agent-operations/CONTROL.json`. The runner supplies the UTC time and uses the unchanged planner fetched from main commit `bec2c5c2cc23761a75c3c47f86fb9986a6408dc0`. The helper verifies its Git blob, SHA-256 and the currently published main planner blob before execution.

## Installation and smoke

Install the following three files on the inbox branch. The supplied request is read-only. The test fixtures and source receipts belong in the scientific worker archive.

| Source | Destination on the inbox branch |
|---|---|
| `w19-lease-relay.yml` | `.github/workflows/w19-lease-relay.yml` |
| `relay.py` | `research/math-fleet-relay/w19/relay.py` |
| `request.json` | `research/math-fleet-relay/w19/request.json` |

The helper's SHA-256 is pinned separately in both workflow steps. Recompute and review both pins when changing the helper. A diagnostic push may install all three files together. Check the inspection artifact has `outcome=diagnostic`, the expected planner pin, both immutable heads and blobs, and a complete hypothetical claim decision. The application job should be skipped. A new push changing only the request file can then exercise a real lease operation. GitHub Actions must permit the application job's contents write, and the operations branch rules must allow the resulting GitHub App commit. An Actions run launched with its ordinary GITHUB_TOKEN generally cannot enqueue another push-triggered Actions run. The intended sender uses the already-authorized GitHub connector or an authorized user/App token.

## Request contract

The canonical machine-readable envelope is in `request.schema.json`. Requests are UTF-8 JSON objects of at most 2,048 bytes. The runtime rejects duplicate keys, unknown fields and type mismatches. Do not send a token, repository, task, time, ref or path to execute. A run ID is a public identifier with the `w19-` prefix. Reuse the current authorized generation and run ID when renewing or releasing an existing lease.

```json
{"op":"diagnostic","run_id":"w19-relay-smoke"}
```

```json
{"op":"claim","run_id":"w19-20261204-1200"}
```

```json
{"op":"heartbeat","run_id":"w19-20261204-1200","generation":5,"checkpoint":{"commit":"90fbdca3f1aa5dd94fda4fe4cbe04c9a4f885459","path":"research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/CONTINUATION.md"}}
```

```json
{"op":"release","run_id":"w19-20261204-1200","generation":5}
```

The sample numbers illustrate the format. Use the generation and run ID from the actual confirmed claim. Heartbeat and release accept an optional immutable checkpoint under the W19 worker directory. The helper checks that its commit is reachable on the scientific worker branch and that the checkpoint file is present. Claim and diagnostic accept only the operation and run ID.

Each mutation uses one non-forced, single-parent push changing only the request file. Its parent must equal that push event's prior inbox head. The current inbox tip must still equal the event commit. Use a fresh commit and wait for its transaction receipt before sending the next operation. If a later heartbeat has the same JSON fields, serializing it with a different amount of insignificant JSON whitespace creates a new Git request without changing the schema. A mutation request is valid for 30 minutes after its Git committer timestamp. A rerun can confirm an already applied transaction. A fresh write requires the first Actions attempt.

## Transaction and outcome

1. Read both registry files by immutable commit ID and verify each Git blob from its exact bytes. Run the published planner for the fixed catalog ID. Diagnostic uses a hypothetical claim and stops here with a read-only token.
2. For a planned change, check the revision, recorded generation and owner, content blob, and the semantic equality of all other registry fields and tasks. Recheck the inbox and both control heads. Replan on a competing registry write.
3. Use `expectedHeadOid` on the sole GitHub mutation. GitHub checks the current parent and appends a normal child commit to the named operations branch. A request marker in the message records its immutable inbox commit, the legacy head and the planning time. No control ref is created or force-updated.
4. Verify the accepted commit's sole parent, exact file bytes, new blob, current reachability and current task record. After an ambiguous response, search the operations history for the request marker and independently replay the original plan from the exact saved parent, legacy head and timestamp. If the branch advanced without the request, retry against new heads. One invocation makes at most five planning attempts. An unchanged operations head with an unconfirmed mutation gives a failed reconciliation receipt and no second mutation. Reinspect the branch and receipt before issuing another request.
5. All original planner decisions, including proposed `content`, are retained in the transaction artifact. Console output contains the outcome name only. The two read-only registry snapshots may be from different instants. GitHub can atomically compare the operations head while appending its child. The protocol rechecks the legacy head before mutation and records a changed legacy head after mutation as `applied_legacy_moved`; this is a committed change requiring reconciliation. A later superseding operations record is reported separately.

Job success for a mutation requires `applied`, `applied_reconciled`, `already_applied` or a genuine same-run `already_owned` verdict. Check the confirmed current record, expiration, task, run ID and generation before relying on a lease. Busy, legacy-owned, blocked, stale and generation-mismatch decisions do not grant ownership. `already_applied` means that exact inbox commit was previously applied. Inspect its original operation, especially when that operation was release. Replayed claims and heartbeats also require a new read-only planner decision confirming the same currently owned generation against both freshly captured registries. GitHub can replace pending runs in one concurrency group, so a missing receipt cannot be interpreted as a successful transaction.

The diagnostic job has contents read. The application job has contents write and no other requested repository permissions. Its two third-party GitHub-owned actions are commit-pinned and checkout does not persist credentials. All network destinations in the helper are fixed to the GitHub API with redirects disabled. No caller value is used as shell or Python code. GitHub contents-write permissions are repository-scoped. Writers allowed to replace this workflow on the inbox branch must be trusted to administer this relay. Branch rules restricting workflow changes and force pushes can enforce that trust boundary.

## Offline verification

Run `python3 -B research592/lease-relay/tests/test_relay.py` from the working directory containing this packet. Core tests require Python 3.11+ and Git. The test fixtures are compressed copies of the real registry bytes, with immutable Git object IDs checked in the first test. The simulated transport exercises ownership and ref races, timeout reconciliation, invalid generations and mixed-path pushes. A separate Git repository created under a temporary directory tests exact-parent updates, a stale expected-parent rejection, the single changed path, and preservation of an unrelated tree entry. No test credentials or network are required. A local diagnostic receipt produced by the pinned planner is included for comparison with the hosted smoke artifact.

The GitHub schema defines the expected head and one-commit behavior of the mutation. The contents API also supplies the Git blob SHA for the immutable file. [Commit mutation and input](https://docs.github.com/en/graphql/reference/commits) · [Branch and file input types](https://docs.github.com/en/graphql/reference/git)
