#!/usr/bin/env python3
"""Validate and freeze the read-only, bounded E64 publication-priority evidence."""
from pathlib import Path
import datetime
import hashlib
import json

HERE = Path(__file__).resolve().parent
SESSION = "sess-20261211-2304-n2xr"
TARGET = "proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean"
FORK = "fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab"
BASE = "c222c2e6059b7489cb6a4632beb43a73ba3f210b"
TREE = "93b024d561903560899db51c1c3c3cc7d8654b81"
CURRENT = "0fd15c1daa1426fa8cfc4054d08be9c12df5ccfe"
TESTED_TOOLS = "a5c506804bdf1b324f0661b44ec58f93eab1952b"
FINAL_TOOLS = "83f9c965455be41ed173b8ee5ab2ce9eae341a31"
DATA = "5830d85bc1e58a2bf0ed553f725d1fe3efd1589d"
CRITICAL = {
    "check.sh": "84414348e06261a37e47ac0973cc387e8e8ec182",
    "lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "proof_checkout.py": "a76434322d636a059bee6892d474ebcd23d03242",
    "oma_guard.lean": "b706f59bb5a3532a0bbff16dc0ca4003d4095aa2",
    "oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
}
def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def digest(path):
    data = path.read_bytes()
    return {"path": path.name, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), "git_blob": blob(data)}
def check(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)
raw = json.loads((HERE / "github-observations.json").read_text())
obs = raw["observations"]
check(raw["session_id"] == SESSION and raw["target_path"] == TARGET, "scope")
check(raw["remote_mutations"] is False, "read-only observations")
check(obs["main_ref_final"]["response"]["object"]["sha"] == CURRENT, "final main")
check(obs["main_commit_final"]["response"]["sha"] == CURRENT, "main commit")
final_root = obs["main_root_final"]["response"]
check(final_root["sha"] == obs["main_commit_final"]["response"]["tree"]["sha"], "main tree")
check(not final_root["truncated"], "root tree completeness")
root_map = {r["path"]: r for r in final_root["tree"]}
check(root_map["tools"]["sha"] == FINAL_TOOLS and root_map["data"]["sha"] == DATA, "final tools/data")
for k in ("target_contents", "target_contents_final"):
    check(obs[k]["is_error"] and obs[k]["response"].get("error_data", {}).get("status") == "404", k + " exact path 404")
import_bytes = obs["parent_import_final"]["response"].encode("utf-8")
check(blob(import_bytes) == "f718ee013540f81edbcdcfc0f0967711bcc8c1ac", "canonical prerequisite identity")
check(obs["parent_import"]["response"].encode("utf-8") == import_bytes, "prerequisite unchanged across observation")
old_tools = obs["tools_tree"]["response"]
new_tools = obs["tools_tree_final"]["response"]
check(old_tools["sha"] == TESTED_TOOLS and new_tools["sha"] == FINAL_TOOLS, "tools roots")
check(not old_tools["truncated"] and not new_tools["truncated"], "tools tree completeness")
old_map, new_map = ({r["path"]: r for r in q["tree"]} for q in (old_tools, new_tools))
changed = [p for p in set(old_map) | set(new_map)
    if tuple(old_map.get(p, {}).get(k) for k in ("sha", "mode", "type"))
    != tuple(new_map.get(p, {}).get(k) for k in ("sha", "mode", "type"))]
check(changed == ["merger_loop.sh"], "exact tools delta")
check(old_map["merger_loop.sh"]["sha"] == "9b70c841b1be29c11337d2a1c85eeed3f2c591a3", "old merger loop")
check(new_map["merger_loop.sh"]["sha"] == "84d00f43a780d8cb7129dd3b7a584b2dc5bd19be", "new merger loop")
for path, sha in CRITICAL.items():
    check(old_map[path]["sha"] == sha == new_map[path]["sha"], "critical " + path)
data_tree = obs["data_tree"]["response"]
check(data_tree["sha"] == DATA and not data_tree["truncated"], "data tree")
catalog = next(r for r in data_tree["tree"] if r["path"] == "catalog.json")
check(catalog["sha"] == "9c9b1d20803851094031450fef9edfa7c1ff393a", "catalog")
for k in ("fork_ref", "fork_ref_final"):
    check(obs[k]["response"]["object"]["sha"] == FORK, "accepted fork unchanged")
commit = obs["fork_commit"]["response"]
check(commit["sha"] == FORK and commit["tree"]["sha"] == TREE, "actual accepted fork tree")
check([p["sha"] for p in commit["parents"]] == [BASE], "actual accepted fork sole parent")
for k in ("same_head_upstream", "same_head_fork", "same_head_upstream_final", "same_head_fork_final"):
    check(not obs[k]["is_error"] and obs[k]["response"] == [], "same-head PR list " + k)
child = obs["child_pr_final"]["response"]
check(child["number"] == 259847 and child["state"] == "open" and child["merged"] is False, "separate child status")
check(child["head"]["sha"] == "2e6577488179bb2a87897d6e31778b459a668bc3", "separate child unchanged")
normal = raw["current_union_normal_pr_readbacks"]
check(len(normal) == 321 and len({r["number"] for r in normal}) == 321, "normal PR union")
check(sum(len(r["filenames"]) for r in normal) == 531, "normal filename count")
for r in normal:
    check(r["head_stable"] and r["before"]["head"] == r["after"]["head"], "head bracket")
    check(r["file_count_matches"] and len(r["filenames"]) == r["after"]["changed_files"], "complete filename count")
    check(r["after"]["state"] == "open" and TARGET not in r["filenames"] and r["exact_matches"] == [], "normal PR target match")
exception = raw["opaque_pr_exception"]
check(exception["number"] == 261717 and exception["head_stable"], "422 exception bracket")
check(exception["before"]["head"] == exception["after"]["head"] == "d8776cdff34a239e4a1a58c29ee11f357bfc96d8", "422 immutable head")
check(exception["filenames"] == ["reductions/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.lean"], "422 observed filename")
check(exception["exact_matches"] == [], "422 exact filename")
ep = exception["exact_path_response"]["value"]
check(ep["isError"] and ep["structuredContent"]["error_data"]["status"] == "404", "422 exact target absent at head")
selected = {p["number"] for name, page in raw["roster_pages"].items() if name.startswith("updated_page_")
    for p in page["rows"] if p["updated_at"] >= raw["selection_cutoff"]}
tail = {p["number"] for p in raw["roster_pages"]["updated_tail_page_1"]["rows"] if p["updated_at"] >= raw["tail_cutoff"]}
check(len(selected) == 279 and len(tail) == 49 and len(tail - selected) == 43, "bounded selection accounting")
check({r["number"] for r in normal} | {261717} == selected | tail, "selection fully accounted")
natives = [json.loads(p.read_text()) for p in sorted(HERE.glob("native-refresh-*.json"))]
check(len(natives) == 2, "two native refreshes")
for native in natives:
    check(native["all_responses_valid"] and not native["any_exact_filing_observed"], "native priority")
    for r in native["rows"]:
        check(r["http"] == 200 and r["valid_exact_path_response"] and not r["occupied"], "native exact response")
        data = json.loads(r["body"])
        check(data["earliest"] == {}, "native empty exact map")
        if r["name"] == "signed":
            check(data["enabled"] is True and data["live"] is True, "live signed queue")
last_native = natives[-1]
limits = [
    "This is a bounded observation, not a global no-competitor claim, lock, or publication authorization.",
    "The four 100-row open-PR pages are ordered by updated time and include older PRs updated after the prior snapshot began. They were not acquired atomically: pagination can race with concurrent updates. The closing 100-row tail reduces but cannot eliminate that race.",
    "Exact filename checks cover 322 distinct selected PRs. For 321 PRs, head brackets are stable and all-page filename counts equal changed_files. PR #261717 has an explicit HTTP 422 full-metadata exception: one unrelated returned filename and a separate exact-target 404 at its stable immutable head; its changed_files count is unavailable.",
    "Both pending views are cached asOf 2026-12-12T02:04:36.488Z and were about 974 seconds old at the final native read. HTTP response freshness does not make this snapshot live. The signed queue independently reports enabled=true and live=true.",
    "No exact-head PR was present in the observed all-state queries for upstream or fork. These results can change after observation, and they say nothing about other uninspected heads.",
    "Official actual-fork acceptance belongs to run 48915412494, fork fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab, base c222c2e6059b7489cb6a4632beb43a73ba3f210b and tools a5c506804bdf1b324f0661b44ec58f93eab1952b. The newer main tools tree 83f9c965455be41ed173b8ee5ab2ce9eae341a31 is not the tested tools tree; only merger_loop.sh changed, while the five critical checker files, catalog and prerequisite identities are unchanged.",
    "This task did not create a PR, update a shared claim, modify mathematical source, or change the existing child PR #259847. Any later authorized isolated evidence checkpoint is reported separately.",
]
report = {
    "session_id": SESSION, "reviewer": "submission_review",
    "status": "PASS_BOUNDED_PRIORITY_REFRESH_WITH_EXPLICIT_LIMITATIONS",
    "target_path": TARGET, "started_utc": raw["started_utc"],
    "evidence_completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "final_observed_main": CURRENT,
    "final_main_ref_observed_utc": obs["main_ref_final"]["completed_utc"],
    "final_main_tree": final_root["sha"], "exact_target_http": 404,
    "prerequisite": {"path": "reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.lean",
        "bytes": len(import_bytes), "sha256": hashlib.sha256(import_bytes).hexdigest(),
        "git_blob": blob(import_bytes), "unchanged": True},
    "actual_accepted_fork": {"repository": "tharunekam/open-math-agents",
        "branch": "submission/erdos64-parent-sess-20261211-2304-n2xr",
        "commit": FORK, "tree": TREE, "sole_parent": BASE,
        "source_bytes": 523692, "source_sha256": "3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409",
        "source_git_blob": "39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5",
        "accepted_run": 48915412494, "tested_tools_tree": TESTED_TOOLS},
    "critical_checkers_unchanged": CRITICAL, "catalog_git_blob": catalog["sha"],
    "tested_tools_tree": TESTED_TOOLS, "newer_observed_tools_tree": FINAL_TOOLS,
    "tools_delta": raw["tools_delta_from_tested_to_final"],
    "same_head_prs": {"upstream": [], "fork": [], "state_filter": "all",
        "observed_utc": obs["same_head_upstream_final"]["completed_utc"]},
    "native_priority": {"file": "native-refresh-20261212T022052Z.json",
        "observed_utc": last_native["observed_utc"], "signed_live_empty": True,
        "pending_snapshots": [{"view": r["name"], "as_of": r.get("snapshot_as_of"),
            "age_seconds_at_completion": r.get("snapshot_age_seconds_at_completion"), "occupied": r["occupied"]}
            for r in last_native["rows"] if r["name"] != "signed"]},
    "direct_pr_scope": {"initial_cutoff": raw["selection_cutoff"], "initial_selected": 279,
        "initial_roster_pages": 4, "tail_cutoff": raw["tail_cutoff"], "tail_selected": 49,
        "tail_new_distinct": 43, "unique_prs": 322, "ordinary_prs": 321,
        "ordinary_filenames": 531, "ordinary_head_brackets_stable": True,
        "ordinary_counts_match": True, "exception_pr": 261717, "exception_filenames": 1,
        "exception_exact_target_at_head_http": 404, "exact_matches": []},
    "preserved_child": {"number": 259847, "state": child["state"],
        "head": child["head"]["sha"], "merged": child["merged"], "mutated": False},
    "limitations": limits, "remote_mutations_in_read_only_review": False,
}
(HERE / "final-priority.json").write_text(json.dumps(report, indent=2) + "\n")
lines = [
    "# E64 final publication-priority refresh", "",
    "Status: PASS_BOUNDED_PRIORITY_REFRESH_WITH_EXPLICIT_LIMITATIONS.", "",
    "Session: " + SESSION + ". Reviewer: submission_review.", "",
    "The exact registered parent target is " + TARGET + ". No exact competing filing was observed in the bounded sources below. This report does not claim the full Erdős64 problem is solved.", "",
    "## Canonical and accepted-fork bindings", "",
    "Final observed canonical main: " + CURRENT + ". Its exact target returned HTTP 404. The required parent import is byte-identical to Git blob f718ee013540f81edbcdcfc0f0967711bcc8c1ac (4447 bytes; SHA256 5ffe011107f2989a02a63221e0036e0a6c60b664c710317ebc733f3f323176e4).", "",
    "The accepted submission branch remains at " + FORK + ", tree " + TREE + ", sole parent " + BASE + ". Official actual-fork acceptance is run 48915412494. This refresh did not alter its mathematical source, tested commit, receipt, or tool bindings.", "",
    "All five critical checker files and catalog 9c9b1d20803851094031450fef9edfa7c1ff393a are unchanged. The full tools tree did advance from tested " + TESTED_TOOLS + " to observed " + FINAL_TOOLS + ". Its sole changed entry is tools/merger_loop.sh: blob 9b70c841b1be29c11337d2a1c85eeed3f2c591a3 (102164 bytes) to blob 84d00f43a780d8cb7129dd3b7a584b2dc5bd19be (105345 bytes). The accepted replay is still bound to the older tested tools tree; it has not been represented as a run on the newer tree.", "",
    "## Filing observations", "",
    "Both upstream and submission-fork all-state queries for this exact submission head returned empty lists. The live signed exact-path queue was enabled and empty. Both pending views were empty but cached asOf 2026-12-12T02:04:36.488Z, about 974 seconds old at their final observation.", "",
    "Four 100-row open-PR pages selected 279 unique PRs updated since the previous native snapshot began at 2026-12-12T01:43:56.003858Z. A closing 100-row tail selected 49 rows, including 43 additional distinct PRs. The combined bounded set has 322 PRs.", "",
    "For 321 ordinary PRs, 531 filenames were read through all-page filename calls. Every head bracket is stable, every filename count agrees with changed_files, and none matches the exact E64 parent path. The remaining PR #261717 has a GitHub HTTP 422 full-metadata exception. Its filename reader returned only reductions/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.lean; a separate exact-target request at stable head d8776cdff34a239e4a1a58c29ee11f357bfc96d8 returned 404. No changed_files count is claimed for this exception.", "",
    "Existing child PR #259847 remains open and unmerged at 2e6577488179bb2a87897d6e31778b459a668bc3. It is a separate target and was not modified.", "",
    "## Limits", "",
] + ["- " + line for line in limits] + [
    "", "## Evidence and verification", "",
    "final-priority.json is the concise machine-readable result. github-observations.json retains canonical/fork readbacks, projected roster observations, individual head/filename readbacks, retries and the 422 exception. The two native-refresh JSON files preserve the exact service bodies and headers. verify-observations.py performs local consistency, Git-blob identity, count and scope checks; it performs no network or remote mutation.", "",
    "SHA256SUMS.json inventories the frozen local files; any later isolated Git checkpoint is reported separately.", "",
]
(HERE / "README.md").write_text("\n".join(lines))
index = {"session_id": SESSION, "files": [digest(p) for p in sorted(HERE.iterdir()) if p.is_file() and p.name != "SHA256SUMS.json"]}
(HERE / "SHA256SUMS.json").write_text(json.dumps(index, indent=2) + "\n")
print(json.dumps({"status": report["status"], "final_main": CURRENT, "unique_prs": 322,
    "normal_filenames": 531, "exception_pr": 261717, "files": index["files"]}, indent=2))
