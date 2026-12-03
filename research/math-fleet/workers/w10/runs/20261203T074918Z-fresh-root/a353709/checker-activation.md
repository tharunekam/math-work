# W10 hosted root checker

The repository-relative files below install a single-root proof checker on `tharunekam/math-work`, branch `research/math-fleet/w10`.

- `.github/workflows/w10-root-check.yml`
- `research/math-fleet/workers/w10/checker/stage.py`

For a selected root, place its exact bytes at `research/math-fleet/workers/w10/runs/<run>/proofs/<target>.lean`. Commit a matching `research/math-fleet/workers/w10/checker/request.json` with the same proof, or in a later commit. An example request shape follows. Substitute an actual 64-digit lowercase SHA256 before use.

```json
{
  "run": "w10-20261203-71932e91-fresh-root",
  "target": "actual-root-id",
  "sha256": "SHA256_OF_EXACT_PROOF_BYTES"
}
```

The branch push must change `request.json`. When the first commit adds the workflow, driver, proof and request together, that same push supplies the matching event. Each later proof revision requires its new SHA256 in the request. The workflow never accepts a command, URL, alternate checker revision, arbitrary path or additional source. The `run` field is a single directory component. Candidate code runs in a credential-free, offline container. The compiler, official checker, mathematical dependencies and candidate input are read-only inside that container. The Formal Conjectures checkout and candidate output directory are private to that run.

The staging driver extracts the exact proof blob from the triggering commit, verifies its SHA256 and the 524,288-byte limit, then places it in the official checker's `proofs/` tree. Upstream lint must identify it as an individual root proof. The upstream checker runs at `a863f1f4d19cd28d108a7c9d19934c556da2caff`. Formal Conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean is 4.33.1 and the Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`. The archived w10 installer, exact dependency manifest, compiler commit and each downloaded package revision are checked. A new upstream checker or a target added after this revision requires refreshing the pinned checker and checking the catalog dependencies.

## Activate and inspect

1. After selecting the target and preparing the candidate, the publisher can commit the two installation files, proof and request to the worker branch. Reconcile the current branch head before the write. The GitHub connector exposes Git blob, tree, commit and non-forced ref operations, as well as normal content writers. The current installation's read metadata does not expose its workflow-file write grant. A normal worker-file write demonstrates content access only. A refusal to add a workflow requires a repository-authorized workflow writer for installation. Once installed, a new candidate changes ordinary proof/request files only.
2. Read back the exact commit and all four path blobs. Query `github_fetch_commit_workflow_runs` with `repo_full_name=tharunekam/math-work`, that commit SHA and `event=push`; its default event is `pull_request`. Match the workflow name `W10 root proof check`. The branch/path trigger requires no manual dispatch. The current connector has no fresh dispatch operation, and local `gh auth status` reports no GitHub login. Manual dispatch normally requires default-branch registration. An empty first query may reflect scheduling delay. Check the same SHA, branch, paths and Actions status before attempting another write.
3. Follow `github_fetch_workflow_run_jobs`, then `github_fetch_workflow_job_steps` or `github_fetch_workflow_job_logs` for diagnostics. For a failed runner that needs another attempt, the connector exposes `github_rerun_failed_workflow_run_jobs` and `github_rerun_workflow_job`, subject to Actions write permission. Pin the exact run ID and attempt when inspecting the response.
4. On completion use `github_fetch_workflow_run_artifacts` and `github_download_workflow_artifact`. Match `w10-root-check-<triggering-sha>-<attempt>` and its artifact digest. Check `inputs.json`, `lint.json`, `lean-version.txt`, `lake-manifest.json`, `check.exit`, `check.log`, and the unchanged `verdict.json`. Only a matching root, official checker exit 0 and a kernel-accepted verdict with the permitted axiom policy document a successful proof check. A setup, staging or compilation failure can leave a partial artifact. Record its actual status and logs.

## Evidence and limitations

The prior w10 push at `f242bdbdac3723b5d9cca11cf1ecc5bda5da9b85` produced successful run `47052755983`, job `144068513505`, and artifact `15694786339` (SHA256 `ddf28796d6cc9b85cc5495b269f4b3dd336667607a6915976a60a07843190766`). The connector independently returned these records, including success for the archived-installer and check steps. This preparation reuses the successful installer, toolchain, ref-trigger and artifact actions. The new root driver and offline container have only local staging, lint and static workflow validation. No new remote workflow was installed, dispatched or executed. [Prior job](https://github.com/tharunekam/math-work/actions/runs/47052755983)

GitHub documents branch and path push filters, default-branch requirements for dispatch, and separate permissions for edits to workflow files. [Push and dispatch events](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows) · [Workflow file permissions](https://docs.github.com/en/rest/repos/contents#create-or-update-file-contents)
