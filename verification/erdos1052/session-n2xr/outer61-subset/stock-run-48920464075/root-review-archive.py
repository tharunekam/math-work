from pathlib import Path
import json, hashlib, zipfile, importlib.util, datetime, stat
P = Path(__file__).resolve().parent
ROOT = P.parents[4]
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
checks = []
def check(name, condition):
    if not condition: raise AssertionError(name)
    checks.append(name)
raw = (P / "artifact.zip").read_bytes()
meta = json.loads((P / "artifact-metadata.json").read_text())
check("original artifact identity", meta["id"] == 16594582666 and len(raw) == meta["size_in_bytes"] == 151169 and sha(raw) == meta["digest"].removeprefix("sha256:") == "24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147")
with zipfile.ZipFile(P / "artifact.zip") as z:
    names = z.namelist()
    check("unique safe archive members", len(names) == len(set(names)) == 23 and all(not Path(n).is_absolute() and ".." not in Path(n).parts and not stat.S_ISLNK(i.external_attr >> 16) for n,i in zip(names,z.infolist())))
    data = {n:z.read(n) for n in names}
index = json.loads(data["SHA256SUMS.json"])
check("complete archive index", len(index) == 22 and {x["path"] for x in index} == set(names) - {"SHA256SUMS.json"})
for x in index:
    check("indexed member " + x["path"], len(data[x["path"]]) == x["bytes"] and sha(data[x["path"]]) == x["sha256"])
    check("expanded member " + x["path"], (P / "archive" / x["path"]).read_bytes() == data[x["path"]])
source = data["submission.lean"]
check("exact accepted source", len(source) == 457496 and sha(source) == "e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978" and blob(source) == "89999144a3303ebbb0bb440a00663fa657407a03")
check("owned source equality", source == (ROOT / "lemmas/E1052Outer61N2xr/Outer61Subset.lean").read_bytes())
old = (P.parent / "original-source.lean").read_bytes()
check("sole repair inverse", source.count("j < i ∧ level j+1=level i".encode()) == 1 and source.replace("j < i ∧ level j+1=level i".encode(), "j<i ∧ level j+1=level i".encode(), 1) == old)
receipt = json.loads(data["receipt.json"])
verdict = json.loads(data["verdict.json"])
commands = json.loads(data["commands.json"])
manifest = json.loads(data["candidate-manifest.json"])
check("official accepted exact target", verdict["verdict"] == "accepted" and verdict["ok"] is True and verdict["errors"] == [] and verdict["target"] == manifest["expected_target"] and verdict["problem"] == manifest["target"] and verdict == receipt["verdict"])
check("receipt identities", receipt["worker_head"] == "7f59ad0ef7d5c223701d106d873b8eb8fcfacaf4" and receipt["base_commit"] == "2a355cce5381d07338e3db2c57fb89a00ec1f6b1" and receipt["tested_commit"] == "733f231a79178a3decb64039d8ebc37613913747" and receipt["tested_tree"] == "d94941f31bf289c3d16ca3fbecd4bd7170b8fa7f" and receipt["exit_code"] == 0)
check("manifest worker bytes", data["candidate-manifest.json"] == (P.parent / "candidate-manifest.json").read_bytes())
check("commands equal receipt", commands == receipt["commands"] and [x["name"] for x in commands] == ["lean-version","formal-pin","lint","stock-check"])
for c in commands:
    check("raw command streams " + c["name"], c["exit_code"] == 0 and sha(data[c["name"]+".stdout"]) == c["stdout_sha256"] and sha(data[c["name"]+".stderr"]) == c["stderr_sha256"])
stock = commands[-1]
check("full canonical stock command", stock["command"] == ["bash","-x","tools/check.sh","proofs/"+manifest["target"]+".lean","/home/runner/work/math-work/math-work/results/verdict.json"] and stock["cwd"] == "/home/runner/work/math-work/math-work/checker")
check("pinned runtime", receipt["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53" and receipt["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474" and "4.33.1" in receipt["lean_version"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean_version"])
check("trusted inputs stable", data["before-trusted-inputs.json"] == data["after-trusted-inputs.json"] and json.loads(data["before-trusted-inputs.json"]) == receipt["trusted_inputs"])
parser = ROOT.parent / "e64-common-review/parse_stock_diagnostics.py"
check("audited parser unchanged", sha(parser.read_bytes()) == "c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb")
spec = importlib.util.spec_from_file_location("outer61_root_parser", parser)
module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
parsed = module.parse_artifact(P / "archive", sha(source))
audit = parsed["audit_observations"]
check("actual dynamic audit positions", audit["expected_generated_lines"] == {"guard":4629,"nonce":4630,"axioms":4631} and parsed["trace_metadata"]["guard_insertion_after_line"] == 4 and parsed["trace_metadata"]["guard_inserted_lines"] == 127)
check("guard and nonce independently bound", audit["position_bound_guard_indices"] == [7] and audit["position_bound_nonce_indices"] == [8] and audit["position_bound_axiom_report_index"] == 9)
check("standard axiom report", audit["reported_axioms"] == ["Classical.choice","Quot.sound","propext"] and audit["reported_axioms_outside_stock_allowlist"] == [])
check("exact nonfatal diagnostic counts", parsed["summary"]["severity_counts"] == {"warning":7,"information":3} and parsed["summary"]["error_record_indices"] == [] and parsed["summary"]["unparsed_record_count"] == 0)
run = json.loads((P / "run-metadata.json").read_text())
check("terminal run bound", run["id"] == 48920464075 and run["head_sha"] == receipt["worker_head"] and run["run_attempt"] == 1 and run["conclusion"] == "success" and meta["workflow_run"]["id"] == run["id"])
out = {"session_id":"sess-20261211-2304-n2xr","reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"result":"PASS_INITIAL_SYNTHETIC_ACCEPTANCE","checks":checks,"source_sha256":sha(source),"source_git_blob":blob(source),"original_zip_sha256":sha(raw),"raw_receipt_sha256":sha(data["receipt.json"]),"raw_verdict_sha256":sha(data["verdict.json"]),"stock_command":stock,"diagnostics":parsed["summary"]["severity_counts"],"axioms":audit["reported_axioms"],"limitations":["Initial accepted staging is synthetic; publication still requires a real clean fork commit and accepted replay.","All seven original nonfatal style warnings are retained; no cosmetic source edits were made.","This is the exact finite Outer61 H2 witness, not the whole Erdős1052 conjecture."]}
(P / "root-archive-review.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"result":out["result"],"checks":len(checks),"output":str(P/"root-archive-review.json")}))

