# W138 paired publication replay

The signed publisher intake was enrolled through [math-work PR 287](https://github.com/tharunekam/math-work/pull/287) and merged at `157699e52021b2b4f4bed142e74945a0aab7f7d6`. The pair contains one four-case Erdős 107 reduction and the proof of its true–false hypothesis. The original W138 release records the approved target, canonical Git tree and PR text. [Worker release](https://github.com/tharunekam/math-work/blob/e7d3b5f407459d4d91da2b701354431ac044778b/research/math-fleet/workers/w138/delivery/READY_FOR_PUBLISH.json)

`staged/manifest.json` maps each submitted filename to its source blob, SHA-256 digest, raw verdict, command and hosted artifact. `staged/overlay/` contains the five central archive changes. `staged/validation.json` records the production archive reader and pair-order checks, as well as an independent reproducible reconstruction of the W138 clean Git tree. `staged/upstream-pr.md` is the worker’s approved upstream text.

## Reproduce the archive and the Git tree

Run in this directory. Both downloads are from public immutable GitHub Actions artifact IDs. The preparation script verifies the service-recorded SHA-256 of each complete ZIP before reading a member.

```bash
mkdir -p input-artifacts/reduction input-artifacts/tf
curl --fail --location https://nightly.link/tharunekam/math-work/actions/artifacts/15928462359.zip --output input-artifacts/reduction/checker.zip
curl --fail --location https://nightly.link/tharunekam/math-work/actions/artifacts/15928134231.zip --output input-artifacts/tf/checker.zip
python prepare.py --artifact-root input-artifacts
python validate.py
```

The scripts need Python 3, Git, and read access to the two public repositories. The included original `ready.json` and production publisher source are checked against their Git blob identities on immutable central commit `da71692b866a09ef77c65064233f932653004a35`. The pre-existing 67 intake records and six pairs retain their values. The validator constructs a private Git commit on canonical base `c1354a8e1b374f54971c39521ecd21c2a18891b4`, and checks that its tree equals the worker's `7cfdf4d509ea8f17cf5804e19342916093f0921a`.

The stock checker accepted the four-case reducer with all four conditional branch interfaces on run 47505745195. Run 47508679096 accepted H3 against the exact same reducer blob in its H3 job. Its separate direct-proof job failed. The signed publisher checks the pair again before sending. The remaining three disjuncts are open.

`python observe.py` reads current signed and upstream priority for the eleven registered and enclosing paths. It refreshes `staged/latest-public-readback.json`. The `--watch` option also retains the signed receipt chain and batch readback when an entry appears.

The pinned publisher's plain `git write-tree` can request unchanged inherited blobs in a cold partial clone. The default replay writes and checks both new source blobs, then uses `git write-tree --missing-ok` for the pre-existing canonical files. `python validate.py --try-unmodified-publisher` runs the pinned unmodified materializer on the same input. The local regression results under `staged/` distinguish this partial-clone behavior from the successful stock Lean checks.
