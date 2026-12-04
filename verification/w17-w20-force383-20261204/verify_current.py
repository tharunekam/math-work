from pathlib import Path
import hashlib,json,os,re,subprocess
here=Path(__file__).resolve().parent
work=Path(os.environ["GITHUB_WORKSPACE"]);repo=work/"upstream";out=work/"receipt";out.mkdir(exist_ok=True)
m=json.loads((here/"manifest.json").read_text())
def git(*args):return subprocess.check_output(["git","-C",str(repo),*args]).decode().strip()
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def entry(path):
 s=git("ls-tree","HEAD","--",path)
 if not s:return None
 bits,name=s.split("\t");mode,kind,h=bits.split()
 assert name==path and kind=="blob" and mode in ["100644","100755"]
 return h
assert git("rev-parse","HEAD")==m["upstream_commit"]
checked=[]
for v in m["trusted"]+m["prerequisites"]+[m["warm_policy"]]:
 assert entry(v["path"])==v["git_blob"],v["path"]
 b=subprocess.check_output(["git","-C",str(repo),"show","HEAD:"+v["path"]])
 assert blob(b)==v["git_blob"]
 if "sha256" in v:assert sha(b)==v["sha256"]
 checked.append(dict(path=v["path"],git_blob=blob(b),sha256=sha(b),bytes=len(b)))
path=m["proof"]["canonical_file"]
assert entry(path) is None
pr=subprocess.run(["python3","-I","tools/proof_checkout.py","--prerequisites",path],cwd=repo,capture_output=True,text=True,check=True)
expected={x["path"]:x["git_blob"] for x in m["prerequisites"]}
actual={s:entry(s) for s in pr.stdout.splitlines() if entry(s) is not None}
assert actual==expected
for s in actual:
 b=subprocess.check_output(["git","-C",str(repo),"show","HEAD:"+s]);dst=repo/s;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(b)
b=(here/"proof.lean").read_bytes()
assert len(b)==m["proof"]["bytes"] and sha(b)==m["proof"]["sha256"] and blob(b)==m["proof"]["git_blob"]
assert not re.search(rb"\b(sorry|admit|axiom|unsafe|sorryAx)\b",b)
assert b"theorem OMA.solution" in b
dst=repo/path;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(b)
lint=subprocess.run(["python3","-I","tools/lint.py",path,"data/catalog.json"],cwd=repo,capture_output=True,text=True)
assert lint.returncode==0 and not lint.stderr
v=json.loads(lint.stdout);assert v["ok"] and not v["errors"] and v["target"]==m["proof"]["type"] and v["theorem"]=="OMA.solution"
assert json.loads((repo/"data/catalog.json").read_text())["meta"]["upstreamCommit"]==m["formal_commit"]
old=json.loads((here/"accepted-verdict.json").read_text())
assert old["verdict"]=="accepted" and old["target"]==v["target"] and old["file"]==path and old["errors"]==[]
assert sha((here/"accepted-verdict.json").read_bytes())==m["official_receipt"]["raw_verdict_sha256"]
git("add","--sparse","--",path)
assert git("diff","--cached","--name-status","HEAD")=="A\t"+path
assert not git("diff","--name-only")
tree=git("write-tree")
result={"scope":"Exact old accepted kernel inputs compared to current upstream; fresh canonical lint and proof-only tree. No second Lean execution claimed.","source_commit":os.environ["GITHUB_SHA"],"upstream":m["upstream_commit"],"original_checker_base":m["accepted_base"],"original_official_run":47317723865,"matching_inputs":checked,"direct_prerequisite_candidates":pr.stdout.splitlines(),"present_prerequisites":actual,"proof_absent_before":True,"proof_sha256":sha(b),"proof_git_blob":blob(b),"proof_bytes":len(b),"tree":tree,"lint_exit":lint.returncode,"lint":v,"original_verdict_sha256":m["official_receipt"]["raw_verdict_sha256"],"equivalent_exact_inputs":True,"pr_created":False}
(out/"current-input-equivalence.json").write_text(json.dumps(result,indent=2)+"\n")
(out/"lint.stdout.json").write_text(lint.stdout)
print("W20_CURRENT_EQUIVALENCE="+json.dumps(result),flush=True)
