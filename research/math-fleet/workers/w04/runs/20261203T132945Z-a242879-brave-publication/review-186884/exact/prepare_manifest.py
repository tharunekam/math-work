"""Independently freeze the full local checker input tree using the submission commit's Git inventory."""
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess

ROOT=Path(__file__).resolve().parent
C=ROOT/"checkout"
WS=ROOT.parents[2]
RT=WS/"lean-runtime"
TARGET="proofs/oeis-a242879.R1.H1.lean"
HEAD="f82de0cdeadff3745ab750c400192dcad3193eb4"
PROOF_HASH="b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153"
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*args,folder=C):
 return subprocess.check_output(["git","--no-optional-locks","--no-lazy-fetch","-C",str(folder),*args])
def oid(kind,b):return hashlib.sha1(kind.encode()+b" "+str(len(b)).encode()+b"\0"+b).hexdigest()
def main():
 raw=git("cat-file","commit","HEAD")
 assert oid("commit",raw)==HEAD
 headers=raw.split(b"\n\n",1)[0].decode().splitlines()
 parents=[r[7:] for r in headers if r.startswith("parent ")]
 tree=next(r[5:] for r in headers if r.startswith("tree "))
 assert parents==["c6ce94df43e97105ba05ba68f44eb6730a15892c"] and tree=="1f97e1912ff54a21a19bfddc791858c114d5e618"
 assert Path(git("rev-parse","--show-toplevel").decode().strip()).resolve()==C.resolve()
 assert subprocess.run(["git","-C",str(C),"symbolic-ref","-q","HEAD"],capture_output=True).returncode==1
 git("diff-index","--cached","--quiet","HEAD","--");git("diff-files","--quiet","--")
 closure=["tools","data","statements/oeis-a242879.lean","reductions/oeis-a242879.R1.lean",TARGET]
 items=[]
 for entry in git("ls-tree","-r","-z","HEAD","--",*closure).split(b"\0"):
  if not entry:continue
  meta,name=entry.split(b"\t");mode,typ,blob=meta.decode().split();path=name.decode()
  p=C/path;sb=p.lstat();assert stat.S_ISREG(sb.st_mode) and typ=="blob";assert mode==("100755" if sb.st_mode&0o111 else "100644")
  b=p.read_bytes();assert oid("blob",b)==blob
  items.append(dict(path=path,mode=mode,git_blob=blob,bytes=len(b),sha256=sha(b)))
 items.sort(key=lambda r:r["path"])
 materialized=[]
 for top in ["tools","data","proofs","statements","reductions"]:
  for p in (C/top).rglob("*"):
   assert not p.is_symlink()
   if p.is_file():materialized.append(p.relative_to(C).as_posix())
 assert sorted(materialized)==[v["path"] for v in items]
 assert next(v for v in items if v["path"]==TARGET)["sha256"]==PROOF_HASH
 frozen={"head_sha":HEAD,"tree_sha":tree,"parents":parents,"files":items}
 (ROOT/"inputs.json").write_text(json.dumps(frozen,indent=2)+"\n")
 (ROOT/"commit.raw").write_bytes(raw)
 aliases={}
 for dn,desired,prefix in [("reductions",closure[3],"R_"),("statements",closure[2],"S_")]:
  paths=[s.decode() for s in git("ls-tree","-r","-z","--name-only",HEAD,"--",dn).split(b"\0") if s]
  def key(path):
   return prefix+"".join(c if c.isalnum() else "_" for c in Path(path).stem)
  matches=[s for s in paths if Path(s).suffix==".lean" and key(s)==key(desired)]
  assert matches==[desired]; aliases[dn]={"module":key(desired),"matching_paths_across_full_head_tree":matches,"tracked_paths_searched":len(paths)}
 fc=RT/"formal-conjectures"; ready=json.loads((RT/"logs/ready.json").read_text());catalog=json.loads((C/"data/catalog.json").read_text())
 assert git("rev-parse","HEAD",folder=fc).decode().strip()==catalog["meta"]["upstreamCommit"]==ready["formal_conjectures"]
 man=json.loads((fc/"lake-manifest.json").read_text())
 for ent in man["packages"]:
  assert git("rev-parse","HEAD",folder=fc/".lake/packages"/ent["name"]).decode().strip()==ent["rev"]==ready["dependencies"][ent["name"]]
 runtime={"catalog_upstream_commit":catalog["meta"]["upstreamCommit"],"compiler_identity_from_previously_verified_runtime":ready["lean"],"compiler_binary_sha256":sha((RT/"lean-4.33.1-linux/bin/lean").read_bytes()),"lake_manifest_sha256":sha((fc/"lake-manifest.json").read_bytes()),"dependency_commits":ready["dependencies"],"boot_receipt_sha256":sha((RT/"logs/ready.json").read_bytes()),"cached_modules":{}}
 for mod,srcpath in [("OMAReductions/R_oeis_a242879_R1",closure[3]),("OMAStatements/S_oeis_a242879",closure[2])]:
  p=fc/(mod+".lean");ob=fc/".lake/build/lib/lean"/(mod+".olean")
  assert p.read_bytes()==(C/srcpath).read_bytes() and ob.is_file()
  runtime["cached_modules"][mod]={"source_path":str(p),"source_sha256":sha(p.read_bytes()),"olean_path":str(ob),"olean_sha256":sha(ob.read_bytes())}
 cm=[("lean-distribution",(RT/"lean-4.33.1-linux").resolve()),("mathlib-packages",(fc/".lake/packages").resolve()),("worker-runtime",fc)]
 mounts={}
 for k,p in cm:
  mount=subprocess.check_output([str(RT/"bin/readonly-cache"),"findmnt","-T",str(p),"-nr","-o","OPTIONS"],text=True).strip()
  assert ("rw" if k=="worker-runtime" else "ro") in mount.split(",");mounts[k]={"path":str(p),"mount_options":mount}
 runtime["mounts_checked_no_compiler"]=mounts
 (ROOT/"runtime.json").write_text(json.dumps(runtime,indent=2)+"\n")
 approved=json.loads((ROOT.parent/"source-audit.json").read_text()); gate=approved["canonical_static_gate"];assert gate["ok"] and gate["target"]=="OMA.R_oeis_a242879_R1.H1"
 command=["python3","-I","tools/lint.py",TARGET,"data/catalog.json"];got=json.loads(subprocess.check_output(command,cwd=C));assert got==gate
 (ROOT/"stock-lint.json").write_text(json.dumps(got,indent=2)+"\n")
 meta={"status":"prepared; no compiler/official checker run","at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"author":"AlexZander-666","pr":"https://github.com/lefttosolve2/open-math-agents/pull/186884","head":HEAD,"tree":tree,"parent_from_raw_commit":parents,"commit_raw_sha256":sha(raw),"input_count":len(items),"group_counts":dict(collections.Counter(x["path"].split("/")[0] for x in items)),"total_materialized_source_bytes":sum(x["bytes"] for x in items),"input_manifest_sha256":sha((ROOT/"inputs.json").read_bytes()),"runtime_manifest_sha256":sha((ROOT/"runtime.json").read_bytes()),"file":TARGET,"proof_sha256":PROOF_HASH,"stock_checker_sha256":sha((C/"tools/check.sh").read_bytes()),"stock_lint_passed":True,"exact_expected_guard":"example : _root_.OMA.R_oeis_a242879_R1.H1 := _root_.OMA.solution","required_merged_module_resolution":aliases,"expected_axiom_allowlist":["propext","Classical.choice","Quot.sound"],"git_index_version":int.from_bytes((C/'.git/index').read_bytes()[4:8],"big"),"unmaterialized_history_note":"An unrelated .github issue-template blob is absent from the shared partial-clone objects. Git checkout emitted a warning while computing its index, exited zero, and the private index subsequently matched HEAD. All 105 selected source objects, modes and physical files matched. The foreign parent object itself is absent. The raw commit authenticates its parent ID."}
 (ROOT/"preflight.json").write_text(json.dumps(meta,indent=2)+"\n")
 print(sha((ROOT/"inputs.json").read_bytes()),len(items),meta["group_counts"])
if __name__=="__main__":main()
