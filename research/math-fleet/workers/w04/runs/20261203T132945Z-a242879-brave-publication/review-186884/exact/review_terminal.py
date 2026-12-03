"""Read the per-file verdict and rebind its raw evidence without invoking Lean."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
checkout = root / "checkout"
tag = "foreign-check-v1"
source = "proofs/oeis-a242879.R1.H1.lean"
candidate = checkout / source
target = "OMA.R_oeis_a242879_R1.H1"
theorem = "OMA.solution"
head = "f82de0cdeadff3745ab750c400192dcad3193eb4"
proof_sha = "b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153"
manifest_sha = "e28eb37f57ef4e26f6ec8675b595f0987adab0e58a78047b88b36032314e2e18"

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def artifact(name):
    return checkout / f"{tag}-{name}"

def readjson(name):
    return json.loads(artifact(name).read_bytes())

run = readjson("run.json")
verdict = readjson("verdict.json")
assert run["status"] == "finished"
assert run["executed_git_head_before"] == run["executed_git_head_after"] == head
assert run["source_unchanged"] and run["execution_inputs_unchanged"]
assert run["proof_sha256_before"] == run["proof_sha256_after"] == digest(candidate) == proof_sha
assert run["inputs_before_sha256"] == run["inputs_after_sha256"] == digest(root / 'inputs.json') == manifest_sha
for name in ["inputs-before.json", "inputs-after.json"]:
    assert digest(artifact(name)) == manifest_sha
assert run["verdict_sha256"] == digest(artifact("verdict.json"))
assert run["bash_trace_sha256"] == digest(artifact("bash-trace.log"))
assert verdict["theorem"] == theorem and verdict["target"] == target
assert run["verdict"] == verdict["verdict"] and run["reason"] == verdict["reason"]
trace = artifact("bash-trace.log").read_text()
guard = f"example : _root_.{target} := _root_.{theorem}"
assert f"+ GUARD='{guard}'" in trace
compiler_exit = int(re.findall(r"^\+ RC=(-?\d+)$",trace,re.MULTILINE)[-1])
assert compiler_exit == run["candidate_compiler_exit_code"]
axes = []
if verdict["verdict"] == "accepted":
    assert compiler_exit == run["exit_code"] == run["wrapper_exit_code"] == 0
    marker = re.search(r"^\+ NONCE=(OMA_AUDIT_[a-f0-9]{32})$", trace, re.MULTILINE)[1]
    lines = verdict["log"].splitlines()
    index = lines.index(marker)
    assert lines.count(marker) == 1
    actual = None
    for line in lines[index+1:]:
        match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", line)
        if match:
            assert actual is None
            actual = [s.strip() for s in match[1].split(",")]
        elif line == "'OMA.solution' does not depend on any axioms":
            assert actual is None
            actual = []
    assert actual is not None, "foreign verdict lacked a direct axiom report after the authentic marker"
    axes = actual
    assert set(axes) <= {"propext","Classical.choice","Quot.sound"}
    assert "+ AX=OK\n" in trace
keys = ["started_at", "finished_at", "elapsed_seconds", "candidate_compiler_exit_code", "exit_code", "wrapper_exit_code", "waited_children_maxrss_kib","executed_git_head_before","executed_git_head_after","execution_tree_sha","execution_parents","checked_input_count","inputs_before_sha256","inputs_after_sha256","proof_sha256_before","proof_sha256_after","proof_bytes","checker_sha256"]
report = {k:run[k] for k in keys}
artifacts = ["run.json", "verdict.json", "inputs-before.json","inputs-after.json","bash-trace.log","output.log","progress.jsonl"]
report.update(author="AlexZander-666", pr=186884, repository="lefttosolve2/open-math-agents", reviewed_file=source, theorem=theorem, target=target, guard=guard, actual_axioms=axes if verdict['verdict']=='accepted' else None,
 verification="independent local run of the upstream head's stock per-file checker", official_verdict=verdict["verdict"], official_reason=verdict["reason"], files_sha256={name:digest(artifact(name)) for name in artifacts})
(root/"terminal-review.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
