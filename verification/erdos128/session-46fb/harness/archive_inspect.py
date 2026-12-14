#!/usr/bin/env python3
"""Preserve and print actual frozen Lean diagnostics; never reinterpret failure."""
from pathlib import Path
import argparse,hashlib,io,json,os,re,sys,zipfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
from remote_publish import download_artifact,publish,git,PREFIX,BRANCH
def main():
 p=argparse.ArgumentParser();p.add_argument("--repository",type=Path,required=True);a=p.parse_args()
 assert os.environ.get("GITHUB_ACTIONS")=="true"
 repo=a.repository.resolve()
 control=json.loads((repo/PREFIX/"harness/active.json").read_text())["inspect"]
 aid=control["artifact_id"];rid=control["run_id"];expected=control["artifact_sha256"];source=control["source_commit"]
 assert type(aid) is int and aid>0 and type(rid) is int and rid>0
 assert re.fullmatch("[0-9a-f]{64}",expected) and re.fullmatch("[0-9a-f]{40}",source)
 raw=download_artifact(aid);assert hashlib.sha256(raw).hexdigest()==expected
 out=repo/PREFIX/"checks"/("run-"+str(rid));out.mkdir(parents=True,exist_ok=True)
 (out/"artifact.zip").write_bytes(raw)
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  verdict=json.loads(z.read("e128-verification/verdict.json"))
  assert verdict["source_commit"]==source and verdict["github_run"]==str(rid)
  print("GENUINE_VERDICT "+json.dumps(verdict,sort_keys=True),flush=True)
  for name in z.namelist():
   path=Path(name)
   if path.parent==Path("e128-verification") and (path.suffix in {".json",".stdout",".stderr"} or path.name=="SHA256SUMS"):
    data=z.read(name);(out/path.name).write_bytes(data)
    if data and "-compile-" in path.name and path.suffix in {".stdout",".stderr"}:
     print("GENUINE_DIAGNOSTIC_BEGIN "+path.name,flush=True)
     print(data[:100000].decode(errors="replace"),flush=True)
     print("GENUINE_DIAGNOSTIC_END "+path.name,flush=True)
 git(repo,"config","user.name","tharunekam");git(repo,"config","user.email","tharunekam@users.noreply.github.com")
 git(repo,"checkout","-b",BRANCH)
 publish(repo,[str(p.relative_to(repo)) for p in out.iterdir() if p.is_file()],
  "checkpoint: preserve raw strict Lean diagnostics run"+str(rid))
if __name__=="__main__":main()
