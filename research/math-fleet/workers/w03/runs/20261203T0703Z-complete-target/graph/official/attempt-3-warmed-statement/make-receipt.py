import hashlib
import json
import re
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
official = out.parent
candidate = official / "candidate"
source_inputs = official / "attempt-2-canonical-staging" / "inputs.json"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
git = lambda *args: subprocess.check_output(["git", "-C", str(candidate), *args], text=True).strip()
inputs = read(source_inputs)
inputs.update(attempt=3, start_utc=(out/"start-utc.txt").read_text().strip(),
              command=read(out/"start.json")["command"])
inputs["locked_harness"] = {"path":str(out/"run.sh"),"sha256":sha(out/"run.sh")}
inputs["attestation"] = ("Unmodified upstream checker with default source staging and exact canonical "
                         "on-disk closure. One trusted root statement was built normally before this run.")
inputs["prerequisite_recovery_receipt_sha256"] = sha(official/"dependency-diagnostic"/"receipt.json")
inputs["closed_process_monitor"] = {"path":str(out/"watch.py"),"sha256":sha(out/"watch.py")}
assert inputs["local_candidate"]["head"] == git("rev-parse","HEAD")
assert inputs["local_candidate"]["base"] == git("rev-parse","HEAD^")
assert inputs["local_candidate"]["diff"] == git("diff-tree","--no-commit-id","--no-renames","--name-status","-r","HEAD^","HEAD")
assert git("status","--porcelain") == ""
for item in [inputs["local_candidate"]["proof"],*inputs["bound_canonical_inputs"]]:
    path = candidate/item["path"]
    assert sha(path) == item["sha256"] and git("hash-object",str(path)) == item["blob"]
(out/"inputs.json").write_text(json.dumps(inputs,indent=2)+"\n")
if not (out/"guarded.exit").exists():
    raise SystemExit(0)
verd = read(out/"verdict.json")
fc = Path(inputs["runtime"]["runtime_path"])/"formal"
staged=[]
for name, dep in read(official/"merged-closure.json").items():
    path = fc/(name.replace(".","/")+".lean")
    assert sha(path) == dep["sha256"]
    olean=fc/".lake/build/lib/lean"/(name.replace(".","/")+".olean")
    artifact=({"path":str(olean),"bytes":olean.stat().st_size,"sha256":sha(olean)} if olean.is_file() else None)
    staged.append({"module":name,"blob":dep["blob"],"sha256":dep["sha256"],"path":str(path),"olean":artifact})
ex = int((out/"check.exit").read_text())
guarded = int((out/"guarded.exit").read_text())
assert guarded==ex
if verd["verdict"]=="accepted":
    assert ex==0 and verd["ok"] is True and not verd["errors"]
    assert verd["theorem"]=="OMA.solution" and verd["target"]=="OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1"
    m=re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",verd["log"])
    if m: axioms=[a.strip() for a in m[1].split(",")]
    else:
        assert "'OMA.solution' does not depend on any axioms" in verd["log"]
        axioms=[]
    assert set(axioms) <= {"propext","Classical.choice","Quot.sound"}
else:
    axioms=None
d={"scope":"Local execution of the unmodified canonical tools/check.sh",
   "candidate":inputs["local_candidate"],"canonical_base":inputs["local_candidate"]["base"],
   "target_path":inputs["target_path"],"repository":inputs["upstream"],"runtime":inputs["runtime"],
   "checker":next(e for e in inputs["bound_canonical_inputs"] if e["path"]=="tools/check.sh"),
   "start_utc":inputs["start_utc"],"end_utc":(out/"end-utc.txt").read_text().strip(),
   "runtime_lock":"exclusive during compilation, fresh full cache guard passed before and after checker",
   "checker_exit":ex,"guarded_exit":guarded,"inputs_sha256":sha(out/"inputs.json"),
   "attempt":3,"prerequisite_recovery_receipt_sha256":inputs["prerequisite_recovery_receipt_sha256"],
   "staged_merged_ancestors":staged,"command":inputs["command"],"cwd":str(candidate),
   "canonical_root_type_guard":"example : _root_.OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1 := _root_.OMA.solution",
   "raw_verdict":verd,"observed_axioms":axioms,"type_guard_and_axiom_audit_passed":verd["verdict"]=="accepted",
   "raw_files_sha256":{f:sha(out/f) for f in ["verdict.json","check.stdout","check.stderr","harness.stdout","harness.stderr","run.sh","watch.py","process.jsonl","end.json","guarded.exit"]},
   "earlier_checks":[{"attempt":1,"raw_verdict_sha256":sha(official/"attempt-1-git-stager"/"verdict.json")},{"attempt":2,"raw_verdict_sha256":sha(official/"attempt-2-canonical-staging"/"verdict.json")}],
   "runtime_toolchain_deduplication_observation":read(out/"toolchain-hardlink-observation.json"),
   "publication_status":"This receipt records a local check only."}
(out/"receipt.json").write_text(json.dumps(d,indent=2)+"\n")
print(verd["verdict"],sha(out/"verdict.json"),sha(out/"receipt.json"),axioms)
