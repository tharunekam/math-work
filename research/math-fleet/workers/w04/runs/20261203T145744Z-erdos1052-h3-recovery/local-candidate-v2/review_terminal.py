"""Verify the resulting stock verdict, raw compiler guard and before/after source inventory."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
p=Path(__file__).resolve().parent
c=p/"checkout"
tag="local-c2-attempt1"
def artifact(name):return c/(tag+"-"+name)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def data(f):return json.loads(f.read_bytes())
run=data(artifact("run.json"))
v=data(artifact("verdict.json"))
pre=data(p/"preflight.json")
inputs=data(p/"inputs.json")
assert run["status"]=="finished" and run["source_unchanged"] and run["execution_inputs_unchanged"]
real_head=subprocess.check_output(["git","--no-lazy-fetch","-C",str(c),"rev-parse","HEAD"],text=True).strip()
assert real_head==run["executed_git_head_before"]==run["executed_git_head_after"]==pre["head"]==inputs["head_sha"]
assert run["execution_parents"]==inputs["parents"]==[pre["parent"]]
assert run["execution_tree_sha"]==inputs["tree_sha"]==pre["tree"]
assert run["inputs_before_sha256"]==run["inputs_after_sha256"]==pre["input_manifest_sha256"]==digest(p/"inputs.json")
assert run["checked_input_count"]==len(inputs["files"])==109
for f in ("inputs-before.json","inputs-after.json"):
    assert digest(artifact(f))==pre["input_manifest_sha256"]
assert run["proof_sha256_before"]==run["proof_sha256_after"]==pre["proof_sha256"]==digest(c/v["file"])
assert v["file"]=="proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean"
assert run["checker_sha256"]==digest(c/"tools/check.sh")==pre["stock_checker_sha256"]
assert run["verdict_sha256"]==digest(artifact("verdict.json"))
assert run["bash_trace_sha256"]==digest(artifact("bash-trace.log"))
assert run["exit_code"]==run["wrapper_exit_code"] and run["verdict"]==v["verdict"] and run["reason"]==v["reason"]
trace=artifact("bash-trace.log").read_text()
guard=f"example : _root_.{v['target']} := _root_.{v['theorem']}"
assert v["theorem"]=="OMA.solution" and v["type"]=="step" and guard==pre["exact_expected_guard"]
guard_reached=f"+ GUARD='{guard}'" in trace
codes=re.findall(r"^\+ RC=(-?\d+)$",trace,re.MULTILINE)
compiler_exit=int(codes[-1]) if codes else None
assert compiler_exit==run["candidate_compiler_exit_code"]
assert "++ timeout 1200 lake build "+v["imports"] in trace
candidate_reached="timeout 1800 lake env lean --json " in trace
assert candidate_reached==guard_reached
axes=None
nonce_verified=False
if v["verdict"]=="accepted":
    assert compiler_exit==run["exit_code"]==0 and candidate_reached
    marker=re.search(r"^\+ NONCE=(OMA_AUDIT_[a-f0-9]{32})$",trace,re.MULTILINE)[1]
    lines=v["log"].splitlines()
    assert lines.count(marker)==1
    matches=[]
    for line in lines[lines.index(marker)+1:]:
        m=re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",line)
        if m:matches.append([s.strip() for s in m[1].split(",")])
        elif line=="'OMA.solution' does not depend on any axioms":matches.append([])
    assert len(matches)==1 and "+ AX=OK\n" in trace
    axes=matches[0]
    assert set(axes)<=set(pre["expected_axiom_allowlist"])
    nonce_verified=True
else:
    assert run["exit_code"]!=0 and v["verdict"] in ("fault","rejected")
    assert compiler_exit is not None or v["verdict"]=="fault"
hashes={name:digest(artifact(name)) for name in ["run.json","verdict.json","inputs-before.json","inputs-after.json","bash-trace.log","output.log","progress.jsonl"]}
out={key:run[key] for key in ["started_at","finished_at","elapsed_seconds","candidate_compiler_exit_code","exit_code","wrapper_exit_code","waited_children_maxrss_kib","executed_git_head_before","executed_git_head_after","execution_tree_sha","execution_parents","checked_input_count","inputs_before_sha256","inputs_after_sha256","proof_sha256_before","proof_sha256_after","proof_bytes","checker_sha256"]}
out.update(source_author="parker-spec",source_PR=108944,source_path=v["file"],raw_verdict=v["verdict"],reason=v["reason"],target=v["target"],theorem=v["theorem"],qualified_guard=guard,guard_reached=guard_reached,candidate_compiler_started=candidate_reached,nonce_authenticated=nonce_verified,actual_axioms=axes,raw_log=v["log"],files_sha256=hashes,scope="Local stock per-file checker on the actual attributed commit, with independently rechecked execution input bindings.")
(p/"terminal-review.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("files_sha256","raw_log")},indent=2))
