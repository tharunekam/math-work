# Hosted freeze transport fallback

Session: sess-20261214-0602-3kmy.

The local executor went offline after complete source and reviewed controls were committed at `8cbc80c8f6b7676fbbe01acf25c084308f2f43d1`. The reviewed Python freezer had not executed locally. The inert workflow here moves that same operation to each hosted worker and final runner.

Every job checks out its event commit, fetches literal source `8cbc80c8f6b7676fbbe01acf25c084308f2f43d1` without checking it out, runs the unchanged freezer against that commit, copies the generated draft selector to active.json, and continues through the unchanged binder, pinned runtime, strict compiler, independent kernels and same-run join. The freezer rejects any executable control mismatch against the source commit. Its request has no time, random or runner-path fields, so all seventeen jobs generate identical request bytes. All code, proof and receipt gates remain mandatory; repository permissions remain read-only on the runners.

The workflow is triggered only by its exact workflow path. Source selection now uses the literal workflow SHA. Future proof repairs must update that SHA in both worker and final bootstrap commands, or restore the original pre-generated-selector workflow. Changing active.json alone will not select a new source under this transport adaptation.

GitHub writes during the executor outage use a freshly read shared ref, commit tree and complete ledger followed by a non-forced expected-head compare-and-swap. This preserves concurrent work while native git pull/rebase is unavailable. No native pull is claimed during the outage. The proof source remains on the one shared problem branch.

Both independent harness reviewers found this control-flow adaptation compatible with the reviewed freezer. Exact workflow blob review is recorded separately before activation. This is a verification transport change, not proof acceptance.
