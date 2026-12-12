#!/usr/bin/env python3
"""Second, read-only review of the completed actual-fork V7 artifact; never execute archive data."""
from __future__ import annotations
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

OUT = Path(__file__).resolve().parent
WORKSPACE = OUT.parents[2]
ART = WORKSPACE / "math-work/verification/session-n2xr/stock-run-48915412494"
RUN = 48915412494
JOB = 150441057795
WORKER = "889438831b4982657b2bcda264ed5cda8302020f"
BASE = "c222c2e6059b7489cb6a4632beb43a73ba3f210b"
FORK = "fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab"
TREE = "93b024d561903560899db51c1c3c3cc7d8654b81"
TOOLS_TREE = "a5c506804bdf1b324f0661b44ec58f93eab1952b"
SOURCE = "3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409"
BLOB = "39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5"
TARGET = "Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1"
EXPECTED = "OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1"
PARSER_SHA = "c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb"

def need(ok, why):
    if not ok:
        raise ValueError(why)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def obj(p):
    return json.loads(p.read_bytes())

provenance = obj(OUT / "independent-provenance-v2.json")
base_object = obj(OUT / "independent-base.json")
need(base_object["sha"] == BASE and base_object["tree"]["sha"] == provenance["canonical_root_tree"]["sha"], "Independent canonical root binding")
root_entries = {x["path"]: x for x in provenance["canonical_root_tree"]["tree"]}
need(not provenance["canonical_root_tree"]["truncated"], "Independent canonical root truncated")
for name in ["tools", "data"]:
    need(root_entries[name]["sha"] == provenance["canonical_" + name + "_tree"]["sha"], "Independent trusted subtree binding")
independent = {x["key"]: x for x in provenance["files"]}
for key, row in independent.items():
    need(blob(row["content"].encode()) == row["sha"], "Independent Git readback mismatch: " + key)
manifest_bytes = independent["manifest"]["content"].encode()
manifest = json.loads(manifest_bytes)
need(manifest["candidate_sha256"] == SOURCE and manifest["candidate_bytes"] == 523692, "Manifest source pin")
need(manifest["candidate_git_blob"] == BLOB and manifest["upstream_base"] == BASE, "Manifest Git pins")
need(manifest["target"] == TARGET and manifest["expected_target"] == EXPECTED, "Manifest exact target")
need(manifest["submission_repository"] == "tharunekam/open-math-agents", "Wrong actual fork repository")
need(manifest["submission_commit"] == FORK and manifest["expected_clean_tree"] == TREE, "Wrong actual fork commit/tree")
need(provenance["canonical_tools_tree"]["sha"] == TOOLS_TREE, "Incorrect actual-fork canonical tools tree")
fork_readback = obj(OUT / "independent-readbacks.json")
need(fork_readback["fork_commit"]["sha"] == FORK and fork_readback["fork_commit"]["tree"]["sha"] == TREE, "Independent fork commit/tree")
need([p["sha"] for p in fork_readback["fork_commit"]["parents"]] == [BASE], "Independent fork sole parent")
comparison = fork_readback["fork_comparison"]
need(comparison["ahead_by"] == comparison["total_commits"] == 1 and comparison["behind_by"] == 0, "Independent fork comparison")
need(len(comparison["files"]) == 1 and comparison["files"][0]["filename"] == "proofs/" + TARGET + ".lean" and comparison["files"][0]["status"] == "added", "Independent one-file addition")

run, job, meta = (obj(ART / p) for p in ["completed-run.json", "completed-job.json", "artifact-metadata.json"])
need(run["id"] == RUN and run["head_sha"] == WORKER, "Run identity")
need(run["status"] == "completed" and run["path"] == ".github/workflows/erdos64-parent-n2xr.yml", "Run not completed or wrong workflow")
need(job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == WORKER, "Job identity")
need(job["status"] == "completed", "Job not completed")
need(meta["workflow_run"]["id"] == RUN and meta["workflow_run"]["head_sha"] == WORKER, "Artifact run identity")
need(meta["name"] == "e64-parent-n2xr-" + WORKER and not meta["expired"], "Artifact name/expiration")
zbytes = (ART / "artifact.zip").read_bytes()
need(sha(zbytes) == meta["digest"].removeprefix("sha256:"), "GitHub ZIP digest")
need(len(zbytes) == meta["size_in_bytes"], "GitHub ZIP size")
members = {}
with zipfile.ZipFile(ART / "artifact.zip") as z:
    need(len(z.infolist()) < 200, "Unexpected ZIP member count")
    need(sum(i.file_size for i in z.infolist()) < 100_000_000, "Unexpected ZIP expansion")
    for i in z.infolist():
        p = PurePosixPath(i.filename)
        need(not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename, "Unsafe ZIP path")
        need(not stat.S_ISLNK(i.external_attr >> 16), "ZIP symlink")
        if i.is_dir():
            continue
        need(i.filename not in members, "Duplicate ZIP member")
        need(re.fullmatch(r"[A-Za-z0-9_.-]+", i.filename), "Unexpected nested member")
        members[i.filename] = z.read(i)
index_rows = json.loads(members["SHA256SUMS.json"])
index = {x["path"]: x for x in index_rows}
need(len(index) == len(index_rows), "Duplicate index path")
need(set(index) == set(members) - {"SHA256SUMS.json"}, "ZIP/index set mismatch")
for name, data in members.items():
    need((ART / "archive" / name).read_bytes() == data, "Existing extraction differs: " + name)
    if name != "SHA256SUMS.json":
        need(len(data) == index[name]["bytes"] and sha(data) == index[name]["sha256"], "Indexed bytes: " + name)
receipt = json.loads(members["receipt.json"])
verdict = json.loads(members["verdict.json"])
commands = json.loads(members["commands.json"])
source = members["submission.lean"]
need(members["candidate-manifest.json"] == manifest_bytes, "Independent immutable worker manifest vs archive")
need(sha(source) == SOURCE and len(source) == 523692 and blob(source) == BLOB, "Archived source")
need(source == (WORKSPACE / "math-work" / manifest["candidate_path"]).read_bytes(), "Local submitted candidate differs")
need(source == (WORKSPACE / "math-work/verification/session-n2xr/stock-run-48911708273/archive/submission.lean").read_bytes(), "Actual fork source differs from initial accepted source")
need(receipt["source_sha256"] == SOURCE and receipt["source_bytes"] == len(source) and receipt["proof_blob"] == BLOB, "Receipt source")
need(receipt["worker_head"] == WORKER and receipt["base_commit"] == BASE, "Receipt commit pins")
need(receipt["session_id"] == "sess-20261211-2304-n2xr", "Session mismatch")
need(receipt["target"] == TARGET and verdict["file"] == "proofs/" + TARGET + ".lean", "Target path")
need(verdict["target"] == EXPECTED and verdict["theorem"] == "OMA.solution", "Official exact target")
for k in ["formal_commit", "mathlib_commit"]:
    need(receipt[k] == manifest[k], "Dependency pin: " + k)
for file, field in [("tested-commit", "tested_commit"), ("tested-tree", "tested_tree"), ("proof-blob", "proof_blob")]:
    value = members[file].decode().strip()
    need(re.fullmatch("[0-9a-f]{40}", value) and value == receipt[field], "Tested identity: " + field)
need(receipt["verification_mode"] == "submission_replay", "A synthetic initial receipt is not actual-fork acceptance")
need(receipt["submission_repository"] == "tharunekam/open-math-agents", "Receipt actual fork repository")
need(receipt["tested_commit"] == receipt["submission_commit"] == FORK, "Actual tested fork commit")
need(receipt["tested_tree"] == receipt["expected_clean_tree"] == TREE, "Actual tested fork tree")
expected_binding = {"mode": "submission_replay", "repository": "tharunekam/open-math-agents",
                    "tested_commit": FORK, "tested_tree": TREE, "parents": [BASE],
                    "diff": "A\tproofs/" + TARGET + ".lean", "proof_blob": BLOB,
                    "proof_sha256": SOURCE, "proof_bytes": 523692,
                    "canonical_objects": {"tools": TOOLS_TREE, "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a"}}
need(json.loads(members["before-submission-binding.json"]) == json.loads(members["after-submission-binding.json"]) == receipt["submission_binding"] == expected_binding, "Before/after actual fork bindings")
need(receipt["commands"] == commands and receipt["verdict"] == verdict, "Receipt duplicates")
for c in commands:
    for stream in ["stdout", "stderr"]:
        need(sha(members[c["name"] + "." + stream]) == c[stream + "_sha256"], "Command stream: " + c["name"])
stock = [c for c in commands if re.fullmatch(r"stock-check(?:-after-prebuild)?", c["name"])]
need(bool(stock), "Missing stock command")
for c in stock:
    need(c["command"] == ["bash", "-x", "tools/check.sh", "proofs/" + TARGET + ".lean",
                         "/home/runner/work/math-work/math-work/results/verdict.json"], "Altered stock command")
need(stock[-1]["exit_code"] == receipt["exit_code"], "Final command exit differs")
before, after = (json.loads(members[p]) for p in ["before-trusted-inputs.json", "after-trusted-inputs.json"])
need(before == after == receipt["trusted_inputs"], "Trusted inputs changed")
trusted = {}
for key, prefix in [("canonical_tools_tree", "tools/"), ("canonical_data_tree", "data/")]:
    tree = provenance[key]
    need(not tree["truncated"], "Independent canonical tree truncated")
    trusted.update({prefix + x["path"]: x["sha"] for x in tree["tree"] if x["type"] == "blob"})
need(set(before) == {"tools/check.sh", "tools/lint.py", "tools/proof_checkout.py", "tools/oma_guard.lean", "tools/oma_stage.lean", "data/catalog.json"}, "Unexpected trusted set")
for path, value in before.items():
    need(value["git_blob"] == trusted[path], "Canonical trusted blob: " + path)
for key in ["canonical_check", "canonical_guard"]:
    row = independent[key]
    need(before[row["path"]]["sha256"] == sha(row["content"].encode()), "Independent canonical digest: " + key)
for path, value in json.loads(members["checker-sha256.json"]).items():
    need(before[path]["sha256"] == value, "Staging trusted digest")
version = members["lean-version.stdout"].decode()
need(version == receipt["lean_version"], "Lean receipt version")
need("Lean (version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "Lean version pin")
need(members["formal-pin.stdout"].decode().strip() == manifest["formal_commit"], "Formal pin stdout")
need(json.loads(members["lint.stdout"])["target"] == EXPECTED, "Lint exact target")
log = (ART / "job.log").read_text()
lines = [re.sub(r"^\d{4}-\d\d-\d\dT[0-9:.]+Z ", "", line) for line in log.splitlines()]
need(lines.count("BEGIN_N2XR_STOCK_RECEIPT") == lines.count("END_N2XR_STOCK_RECEIPT") == 1, "Unique raw log receipt")
i, j = lines.index("BEGIN_N2XR_STOCK_RECEIPT"), lines.index("END_N2XR_STOCK_RECEIPT")
need(i < j and json.loads("\n".join(lines[i+1:j])) == receipt, "Raw job log receipt differs")

parser = WORKSPACE / "e64-common-review/parse_stock_diagnostics.py"
need(sha(parser.read_bytes()) == PARSER_SHA, "Reviewed parser changed")
parsed_run = subprocess.run(["python3", str(parser), str(ART / "archive"),
                             "--expected-source-sha256", SOURCE], capture_output=True, check=True)
parsed = json.loads(parsed_run.stdout)
(OUT / "stock-parsed-independent.json").write_bytes(parsed_run.stdout)
need(parsed["official_verdict"] == verdict, "Parser altered official verdict")
text = source.decode()
expected_imports = ["import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2", "import Mathlib"]
need(text.splitlines()[:2] == expected_imports, "Submission imports")
need(text.count("theorem OMA.solution") == 1, "Ambiguous final solution")
need(text.splitlines()[-2:] == ["theorem OMA.solution : " + EXPECTED + " :=", " OMA.aA.main Js Jt"], "Final declaration")
need(not re.findall(r"\b(?:sorry|admit|axiom|unsafe)\b", text), "Unexpected forbidden token")
guard_source = independent["canonical_guard"]["content"]
need(guard_source.startswith("import Lean\n"), "Unexpected guard header")
guard_body = guard_source.removeprefix("import Lean\n")
end = text.index("\n", text.index("\n") + 1)
insertion = [text[:end].count("\n") + 1, guard_body.count("\n") + 2]
generated = text[:end] + "\n" + guard_body + "\n" + text[end:] + "\nGUARD\nNONCE\nAXIOMS\n"
audit_line = generated.count("\n")
need(insertion == [2, 127] and audit_line == 11089, "Independent guard reconstruction")
tm = parsed["trace_metadata"]
need([tm["guard_insertion_after_line"], tm["guard_inserted_lines"]] == insertion, "Trace insertion mismatch")
need(tm["audit_line"] == audit_line, "Trace audit line mismatch")
need(tm["guard_command"] == "#oma_guard proof OMA.solution " + EXPECTED, "Guard target")
need(re.fullmatch("OMA_AUDIT_[0-9a-f]{32}", tm["nonce"]), "Malformed random nonce")
# Independently inspect original JSON records at reconstructed generated lines.
messages = [r["message"] for r in parsed["records"] if r.get("message")]
def at(line):
    return [m for m in messages if m.get("fileName") == tm["generated_file"]
            and m.get("severity") == "information" and not m.get("caption")
            and m.get("pos") == {"line": line, "column": 0}]
guards, nonces, reports = (at(audit_line - k) for k in [2, 1, 0])
accepted = verdict.get("verdict") == "accepted"
reported_axioms = None
if len(reports) == 1:
    match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", reports[0].get("data", "").strip())
    if match:
        reported_axioms = sorted({a.strip() for a in match.group(1).replace("\n", " ").split(",") if a.strip()})
if accepted:
    need(run["conclusion"] == job["conclusion"] == "success", "Accepted result in failed workflow")
    need(receipt["exit_code"] == 0 and verdict["ok"] and verdict["polarity"] == "proof", "Invalid official acceptance")
    need(parsed["summary"]["severity_counts"].get("error", 0) == 0, "Accepted result has parsed errors")
    need(tm["lean_exit_code"] == 0 and tm["stock_axiom_scan_result"] == "OK", "Lean/audit exit")
    need(len(guards) == 1 and guards[0]["data"] == "OMA guard: ok", "Exact positioned guard")
    need(len(nonces) == 1 and nonces[0]["data"] == tm["nonce"], "Exact positioned nonce")
    need(reported_axioms == ["Classical.choice", "Quot.sound", "propext"], "Unexpected axiom report")

originals = []
for name in ["Reducer", "H1", "H2"]:
    b = (WORKSPACE / "math-work/lemmas/E64ParentN2xr/engineering/inputs" / (name + ".lean")).read_bytes()
    row = next(x for x in manifest["originals"] if x["path"].endswith("/" + name + ".lean"))
    need(blob(b) == row["git_blob"], "Original source changed: " + name)
    originals.append({"name": name, "bytes": len(b), "sha256": sha(b), "git_blob": blob(b)})
canonical_import = independent["canonical_import"]
need(canonical_import["sha"] == manifest["expected_import_git_blob"] == "f718ee013540f81edbcdcfc0f0967711bcc8c1ac", "Canonical exact statement import")
h1 = canonical_import["content"].split("def H1 : Prop :=", 1)[1].split("/-- A graph on at least 72", 1)[0]
edges = re.findall(r"\((\d+), (\d+)\)", h1)
need(len(edges) == 77, "Canonical bounded pattern edge count")
report = {
    "session_id": manifest["session_id"], "reviewer": "submission_review",
    "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "review_status": "PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE" if accepted else "PASS_AUTHENTICATED_REJECTION",
    "official_verdict": verdict, "official_exit_code": receipt["exit_code"],
    "run_id": RUN, "job_id": JOB, "worker_commit": WORKER, "base_commit": BASE,
    "artifact_id": meta["id"], "zip_bytes": len(zbytes), "zip_sha256": sha(zbytes),
    "zip_git_blob": blob(zbytes), "zip_members": len(members), "all_indexed_members_verified": len(index),
    "archive_source_sha256": sha(source), "archive_source_bytes": len(source), "archive_source_blob": blob(source),
    "manifest_sha256": sha(manifest_bytes), "receipt_sha256": sha(members["receipt.json"]),
    "tested_commit": receipt["tested_commit"], "tested_tree": receipt["tested_tree"],
    "verification_mode": "submission_replay", "actual_fork_binding": expected_binding, "full_tools_tree": TOOLS_TREE,
    "immutable_worker_readbacks": {k: independent[k]["sha"] for k in ["manifest", "workflow", "driver"]},
    "canonical_trusted_inputs_unchanged": True, "raw_job_log_receipt_equal": True,
    "raw_job_log_sha256": sha((ART / "job.log").read_bytes()),
    "stock_commands": stock, "canonical_prebuild_retry_used": any(c["name"] == "canonical-prebuild" for c in commands),
    "all_command_exit_codes": {c["name"]: c["exit_code"] for c in commands},
    "lean_version": version.strip(), "formal_commit": manifest["formal_commit"], "mathlib_commit": manifest["mathlib_commit"],
    "parsed_summary": parsed["summary"], "independent_guard_reconstruction": {"source_lines": text.count("\n"), "after": 2, "added": 127, "guard": 11087, "nonce": 11088, "axioms": 11089},
    "trace_metadata": tm, "position_bound_guard_messages": guards,
    "position_bound_nonce_messages": nonces, "position_bound_axiom_messages": reports,
    "reported_axioms": reported_axioms, "original_source_bindings": originals,
    "exact_statement": {"type": EXPECTED, "import_blob": canonical_import["sha"], "finite_pattern_edges": len(edges),
                        "hypotheses": "Nonempty finite cubic bipartite graph; excludes4/6/8cycles; cardV<=70.",
                        "conclusion": "Embedding Fin70 into V carrying the exact registered77-edge common cage pattern.",
                        "unresolved_other_scope": "The separate >=72-vertex sibling and full Erdős64 conjecture are not established by this target."},
    "scope": ["Actual tested commit/tree are the published fork commit, bound to the sole canonical parent and exact one-file regular proof addition before and after stock checking.",
              "This authenticates the actual-fork result but does not claim an upstream PR or merge. Fresh filing priority and a usable authorized publication route remain required.",
              "Reviewed parser only lexically decodes raw xtrace; archived source/logs were not executed by this review.",
              "No source, remote repository, PR, workflow, or ownership state was modified."]
}
(OUT / "independent-review.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ["review_status", "official_exit_code", "tested_commit", "tested_tree", "zip_bytes", "zip_sha256", "parsed_summary", "reported_axioms"]}, indent=2))

