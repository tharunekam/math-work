"""Bind existing real lint evidence to a committed Group657 request and freeze it.
This performs no new Lean or lint run, Git mutation, or workflow activation.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def identity(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def save(path, value):
    path.write_text(json.dumps(value, indent=2)+"\n")


def main():
    request = json.loads((HERE/"request.json").read_text())
    before = json.loads((HERE/"request.pending.json").read_text())
    review = json.loads((HERE/"source-review.json").read_text())
    before_review = json.loads((HERE/"source-review.pending.json").read_text())
    lint_path = HERE/"preflight/peer-quadrant-worktree-v1/audit.json"
    lint = json.loads(lint_path.read_text())
    assert request["enabled"] is True and request["provenance"]["source_commit"]
    assert request["provenance"]["third_quadrant"]["source_commit"] == "e97e6dd4e16a76ac136ac6230a71d93c551d29cd"
    assert not review["peer_quadrant_pending"]
    assert before["enabled"] is False and before["provenance"]["source_commit"] is None
    assert review["source_bindings"] == before_review["source_bindings"]
    for key in ("stages","validation_sources","audits","runtime","canonical","execution"):
        assert request[key] == before[key], key
    assert {key:value for key,value in request["upstream"].items() if key!="commit"} == {key:value for key,value in before["upstream"].items() if key!="commit"}
    assert review["passed_checks"] == 62 and all(row["passed"] for row in review["checks"])
    assert lint["status"] == "PASS_STATIC_LINT_ONLY"
    refresh = json.loads((HERE/"upstream-refresh.json").read_text())
    assert request["upstream"]["commit"] == refresh["latest_observed_commit"]
    assert refresh["complete_tools_tree_identical"] and refresh["all_trusted_files_identical"] and refresh["all_canonical_ancestors_identical"] and refresh["changed_tools_data_paths"] == []
    trusted = {row["path"]: row for row in request["upstream"]["trusted_files"]+request["canonical"]}
    for row in lint["trusted_inputs"]:
        assert all(row[key] == trusted[row["path"]][key] for key in ("bytes","sha256","git_blob"))
    assert [row["id"] for row in lint["stages"]] == [row["id"] for row in request["stages"]]
    for checked, row in zip(lint["stages"],request["stages"]):
        assert checked["source_path"] == row["source_path"]
        assert all(checked["source"][key] == row[key] for key in ("bytes","sha256","git_blob"))
        assert checked["source"]["path"] == row["path"]
        assert checked["passed"] and checked["exit_code"] == 0 and checked["expected_fields_match"]
        for stream in ("stdout","stderr"):
            assert identity(lint_path.parent/checked[stream]) == checked[stream+"_identity"]
        assert checked["stderr_identity"]["bytes"] == 0
        assert checked["verdict"]["ok"] is True and checked["verdict"]["errors"] == []
        assert all(checked["verdict"][key] == row["expected"][key] for key in ("type","problem","theorem","imports","target"))
    binding = {"schema":"e107-group657-current-lint-immutable-binding-v1",
               "status":"SEVEN_ACTUAL_CURRENT_LINT_PASSES_BOUND_TO_IMMUTABLE_SOURCE",
               "source_commit":request["provenance"]["source_commit"],
               "upstream_commit":request["upstream"]["commit"],
               "actual_lint_upstream_commit":lint["upstream_commit"],"identical_current_inputs_receipt":"upstream-refresh.json",
               "source_review_identity":identity(HERE/"source-review.json"),
               "lint_report_path":"preflight/peer-quadrant-worktree-v1/audit.json",
               "lint_report_identity":identity(lint_path),
               "all_twelve_source_bindings_identical_to_reviewed_worktree":True,
               "all_seven_actual_lint_sources_match_immutable_request":True,
               "all_thirteen_linter_inputs_match_current_request":True,
               "all_raw_stream_hashes_and_exact_contract_fields_verified":True,
               "duplicate_lint_run_performed":False,"lean_executed":False,
               "canonical_stock_acceptance_claimed":False,"workflow_activated":False,"group657_proved":False}
    save(HERE/"preflight-binding.json",binding)
    core = {name:identity(HERE/name) for name in ("check.py","request.json","e107-packet-group657-df99.yml")}
    (HERE/"README.md").write_text("""# Group657 exact source gate — df99

This inert gate is bound to actual research commit `"""+request["provenance"]["source_commit"]+"""`
and canonical upstream `"""+request["upstream"]["commit"]+"""`.
No workflow activation or stock/native Lean acceptance is claimed by preparation.

The exact final theorem is `E107Group657Df99.closed`, proving the original
third-quadrant H2 for cases `[657,716)`. Its four original certificate leaves
cover `[657,671)`, `[671,682)`, `[682,702)`, and `[702,716)`. The original reducer and each
original leaf differ only by one module-comment marker. The four namespace
wrappers reverse exactly to those original copies. The closure applies the
original reducer to its four solutions and adds no premise. All original
mathematical and certificate credits remain intact.

The separately owned peer Root and third quadrant remain conditional
reductions with four and three explicit hypotheses respectively. The actual peer
quadrant is bound to `e97e6dd4e16a76ac136ac6230a71d93c551d29cd`; its exact inverse
to original reduction08 is retained in `peer-quadrant-review.json`.
This gate does not claim the
larger quadrant, all 990 cases, registered H2, or the registered E107 theorem.

`source-review.json` records 62 exact source/contract checks. All seven actual
unmodified current-linter stages passed with the exact expected fields, zero
exits, empty errors and empty stderr. Raw receipts are retained under
`preflight/peer-quadrant-worktree-v1/`. `preflight-binding.json` verifies every reviewed source
and actual lint input against the immutable request; no duplicate lint run or
invented source commit is used.

The complete hosted gate still requires seven genuine stock checks, seventeen
strict compiler/fresh-kernel pairs, twenty-one literal type examples, thirty-seven
standard-only named axiom reports and forty-one recorded commands. Root is
checked first; downstream execution requires its actual stock acceptance.

`baseline/` retains the actually activated and reviewed Group256 four-leaf driver/request/workflow, the
atomic Group657 claim, and six authenticated canonical source payloads.
`driver-adaptation.patch` records the scoped labels, leaf aliases, actual
`[4,3,4,0,0,0,0]` hypothesis inventory, and exact H2/interval changes. All seventeen
driver helper bodies, current checker, resource limits, guard/nonce policy,
allowed axioms, canonical seeding and failure-artifact behavior remain unchanged.

To reproduce, run `prepare.py` with `--source-repo`, `--upstream-repo`, and the
actual `--source-commit` above and peer `--quadrant-source-commit`, then run
`finalize.py`. The earlier review used `--review-worktree`, the actual peer
`--quadrant-source-commit`, and `--run-lint peer-quadrant-worktree-v1`, explicitly
producing a disabled request while the owned source commit remained pending.
""")
    destinations = {"check.py":"verification/e107-reduced-9538/session-df99/group657/gate/check.py",
                    "request.json":"verification/e107-reduced-9538/session-df99/group657/gate/request.json",
                    "e107-packet-group657-df99.yml":".github/workflows/e107-packet-group657-df99.yml"}
    lines=["# Group657 activation handoff", "", "Parent integration only; this preparation has not activated a workflow.", "",
           "Source commit: `"+request["provenance"]["source_commit"]+"`.",
           "Upstream commit: `"+request["upstream"]["commit"]+"`.",
           "Atomic claim: `"+request["claim_commit"]+"`.", "",
           "| Prepared file | Repository destination | SHA256 |", "| --- | --- | --- |"]
    lines += ["| `"+name+"` | `"+destinations[name]+"` | `"+row["sha256"]+"` |" for name,row in core.items()]
    lines += ["", "After independent final-gate review, integrate these three exact files and retain",
              "the listed evidence. Commit with session sess-20261214-0410-df99, pull with",
              "rebase, and push without force to the existing E107 problem branch. The",
              "workflow's exact push/path trigger starts the run; no dispatch is needed.", "",
              "Bind the actual run and artifact to the resulting Git commit. Claim Group657",
              "acceptance only after the complete seven-stock/seventeen-native gate passes all",
              "twenty-one exact types, thirty-seven standard-only axiom reports and forty-one",
              "commands. Preserve failure evidence for any rejected or incomplete stage.", ""]
    (HERE/"ACTIVATION.md").write_text("\n".join(lines))
    files=["check.py","request.json","e107-packet-group657-df99.yml","prepare.py","finalize.py","README.md","ACTIVATION.md",
           "source-review.json","source-review.pending.json","request.pending.json","preparation-review.json","preflight-binding.json","driver-adaptation.patch","baseline-provenance.json","upstream-refresh.json","executed-lint-upstream-refresh.json",
           "baseline/check.py","baseline/request.json","baseline/e107-packet-group256-8738.yml","baseline/claim.json","baseline/enabled-review.json","baseline/activation-launch.json","peer-quadrant-review.json","preflight/peer-quadrant-worktree-v1/audit.json"]
    files += ["baseline/canonical/"+row["git_blob"]+".lean" for row in request["canonical"]]
    files += ["preflight/peer-quadrant-worktree-v1/"+row[stream] for row in lint["stages"] for stream in ("stdout","stderr")]
    inventory={"schema":"e107-group657-final-file-inventory-v1","status":"FROZEN_FOR_PARENT_REVIEW_AND_INTEGRATION",
               "source_commit":request["provenance"]["source_commit"],"files":[{"path":name,**identity(HERE/name)} for name in files],
               "additional_files":["FINAL_FILE_INVENTORY.json","PREPARATION_SHA256SUMS"],
               "exclude_unreferenced_paths":["preflight/peer-quadrant-worktree-v1/tools/","preflight/peer-quadrant-worktree-v1/data/","preflight/peer-quadrant-worktree-v1/reductions/","preflight/peer-quadrant-worktree-v1/proofs/"],
               "workflow_activated":False,"group657_proved":False}
    save(HERE/"FINAL_FILE_INVENTORY.json",inventory)
    (HERE/"PREPARATION_SHA256SUMS").write_text("".join(identity(HERE/name)["sha256"]+"  "+name+"\n" for name in files+["FINAL_FILE_INVENTORY.json"]))
    print(json.dumps({"core":core,"inventory_identity":identity(HERE/"FINAL_FILE_INVENTORY.json"),
                      "manifest_identity":identity(HERE/"PREPARATION_SHA256SUMS"),"payload_file_count":len(files),
                      "payload_bytes":sum((HERE/name).stat().st_size for name in files),"workflow_activated":False}))


if __name__ == "__main__":
    main()
