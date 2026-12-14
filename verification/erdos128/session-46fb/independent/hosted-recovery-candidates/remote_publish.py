#!/usr/bin/env python3
"""Authorized session46fb hosted receipt recovery and ordinary Git publishing."""
from pathlib import Path
import io,json,os,re,subprocess,urllib.request,urllib.error,zipfile,hashlib
REPO="tharunekam/math-work"
BRANCH="swarm/problem-Erdos128.erdos_128"
SESSION="sess-20261214-0605-46fb"
PREFIX="verification/erdos128/session-46fb"
def git(repo,*args,check=True,timeout=600):
 p=subprocess.run(["git",*args],cwd=repo,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout)
 if check and p.returncode:raise RuntimeError("git "+args[0]+" exit"+str(p.returncode)+": "+p.stderr.decode(errors="replace")[-1500:])
 return p
def allowed_publish_path(path):
 if not isinstance(path,str) or not re.fullmatch(r"[A-Za-z0-9_./-]+",path):return False
 if any(part in {"",".",".."} for part in path.split("/")):return False
 return path.startswith(PREFIX+"/") or re.fullmatch(r"lemmas/E128Session46fb/[A-Za-z][A-Za-z0-9_]*\.lean",path) is not None
def publish(repo,paths,message):
 if not paths or not all(allowed_publish_path(p) for p in paths):
  raise ValueError("Publish paths must remain in the owned evidence or owned Lean namespace")
 git(repo,"add","--",*paths)
 if git(repo,"diff","--cached","--quiet",check=False).returncode==0:return
 git(repo,"commit","-m",f"[problem-Erdos128.erdos_128][{SESSION}] {message} | remaining sorrys: 1")
 for attempt in range(6):
  # Owned output paths are disjoint; any conflict stops instead of overwriting.
  git(repo,"-c","core.editor=true","pull","--rebase","origin",BRANCH)
  pushed=git(repo,"push","origin","HEAD:refs/heads/"+BRANCH,check=False)
  if pushed.returncode==0:
   head=git(repo,"rev-parse","HEAD").stdout.decode().strip()
   git(repo,"fetch","--no-tags","origin","refs/heads/"+BRANCH)
   git(repo,"merge-base","--is-ancestor",head,"FETCH_HEAD")
   print("OWNED_CHECKPOINT_PUSHED "+head,flush=True);return
  print("Normal push failed; refreshing remote head, attempt"+str(attempt+1),flush=True)
 raise RuntimeError("Six ordinary pushes failed; no force attempted")
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def download_artifact(artifact_id=16724866459):
 assert type(artifact_id) is int and artifact_id>0
 req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(artifact_id)+"/zip",
  headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
 try:
  with urllib.request.build_opener(NoRedirect).open(req,timeout=90) as r:return r.read()
 except urllib.error.HTTPError as e:
  if e.code not in (301,302,303,307,308):raise
  url=e.headers["Location"]
  if not url.startswith("https://"):raise ValueError("non-HTTPS artifact redirect")
  # Redirect target receives no API credential.
  with urllib.request.urlopen(url,timeout=180) as r:return r.read()
def recover(repo):
 raw=download_artifact()
 assert hashlib.sha256(raw).hexdigest()=="5602dbc8e5541c2f3d74b7959d69edd2539b9da4e9e1be773ad23d8088b7a974"
 out=repo/PREFIX/"checks/run-49228965434";out.mkdir(parents=True,exist_ok=True)
 (out/"artifact.zip").write_bytes(raw)
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  v=json.loads(z.read("e128-verification/verdict.json"))
  cmds=json.loads(z.read("e128-verification/commands.json"))
  assert v["status"]=="passed" and v["mode"]=="support_lemma"
  assert v["source_commit"]=="01fbcae93fc6542139e9d424d7836c9bbd372b86"
  assert len(v["stages"])==14 and all(s["exit"]==0 for s in v["stages"])
  assert len(v["named_axioms"])==18 and all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in v["named_axioms"].values())
  assert not v["exact_d2_endpoint"] and not v["full_Erdos128_proved"]
  assert all(c["exit_code"]==0 and not c.get("timed_out") for c in cmds)
  for name in z.namelist():
   p=Path(name)
   if p.parent==Path("e128-verification") and (p.suffix==".json" or "named-axioms" in p.name or p.name=="SHA256SUMS"):
    (out/p.name).write_bytes(z.read(name))
 publish(repo,[str(p.relative_to(repo)) for p in out.iterdir() if p.is_file()],
  "proved: archive exact reflection and conditional row receipts")
 print("SUPPORT_ARCHIVE_VALIDATED",flush=True)
if __name__=="__main__":
 import argparse
 p=argparse.ArgumentParser();p.add_argument("--repository",type=Path,required=True);a=p.parse_args()
 repo=a.repository.resolve()
 assert os.environ.get("GITHUB_ACTIONS")=="true"
 git(repo,"config","user.name","tharunekam")
 git(repo,"config","user.email","tharunekam@users.noreply.github.com")
 git(repo,"checkout","-b",BRANCH)
 recover(repo)
