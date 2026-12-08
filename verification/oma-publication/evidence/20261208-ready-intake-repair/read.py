"""Prove the specific production failure, then load every source and checker receipt with the same code."""
import hashlib,json,pathlib,subprocess,sys,time
repo=pathlib.Path("registry").resolve()
sys.path.insert(0,str(repo))
from tools import oma_publish
before="af8567f15395bf1d5cfdbf25a1a21c1a3220ede3"
after="879a25a5cd221b713b74b6826c0a7e5de607cc73"
def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args]).decode().strip()
assert git("rev-parse","HEAD")==after
assert git("rev-parse","HEAD^")==before
assert git("rev-parse",before+":tools/oma_publish.py")==git("rev-parse",after+":tools/oma_publish.py")
try:
    list(oma_publish.archived_ready(repo,before))
except ValueError as error:
    old_error=str(error)
    assert old_error=="invalid submission_groups in the proof archive"
else:
    raise AssertionError("The parent unexpectedly passed")
start=time.monotonic()
rows=list(oma_publish.archived_ready(repo,after)); by={v["path"]:v for v in rows}
manifest=oma_publish.repo_json(repo,after,oma_publish.READY)
prior=oma_publish.repo_json(repo,before,oma_publish.READY)
sier=["reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean","proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean"]
w406=["reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean","reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean","proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean"]
assert len(rows)==len(by)==150 and [r["path"] for r in rows]==[r["path"] for r in manifest["files"]]
assert manifest["files"]==prior["files"] and manifest["paired_submissions"]==prior["paired_submissions"]
assert manifest["submission_groups"]==prior["submission_groups"][:-1] and prior["submission_groups"][-1]==sier
assert manifest["paired_submissions"].count(sier)==1 and manifest["submission_groups"].count(w406)==1
for group in (sier,w406):
    assert all(by[path]["paired_paths"]==group for path in group)
    assert list(v["path"] for v in oma_publish.check_inputs([by[p] for p in group],{by[group[0]]["prerequisite_path"]:"confirmed external prerequisite"}))==group
result={"old_head":before,"new_head":after,"deployed_parser_blob":git("rev-parse","HEAD:tools/oma_publish.py"),"parent_exception":old_error,"emitted_rows":len(rows),"unique_paths":len(by),"checked_source_and_receipt_bytes":2*len(rows),"paired_submissions":len(manifest["paired_submissions"]),"submission_groups":len(manifest["submission_groups"]),"confirmed_order":{"W9061627_Sierpinski":sier,"W406_E1052":w406},"seconds":round(time.monotonic()-start,3)}
pathlib.Path("registered-archive-verdict.json").write_text(json.dumps(result,indent=2)+"\n")
print("DEPLOYED_PUBLISHER_REGISTRY",json.dumps(result),flush=True)
