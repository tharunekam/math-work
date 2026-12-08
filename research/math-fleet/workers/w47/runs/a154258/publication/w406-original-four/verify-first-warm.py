"""Recheck the first exact file, finishing a cold prerequisite build before a stock retry."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

workspace = Path.cwd()
fork = workspace / "submission"
formal = workspace / "formal"
out = workspace / "results"
out.mkdir(exist_ok=True)
manifest = json.loads(Path(__file__).with_name("clean-fork.json").read_text(encoding="utf-8"))

def command(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, encoding="utf-8").strip()

def git(*args):
    return command(fork, "git", *args)

assert git("rev-parse", "HEAD") == manifest["clean_commit"]
assert git("rev-parse", "HEAD^") == manifest["clean_base"]
assert git("rev-parse", "HEAD^{tree}") == manifest["tree"]
assert not git("status", "--porcelain")
assert git("rev-parse","HEAD^:" + manifest["prerequisite"]["path"]) == manifest["prerequisite"]["blob"]
diff = git("diff", "--name-status", "HEAD^", "HEAD").splitlines()
assert sorted(diff) == sorted("A\t" + f["target"] for f in manifest["files"])
assert command(formal,"git","rev-parse","HEAD") == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert command(formal/".lake/packages/mathlib","git","rev-parse","HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
version = command(formal, "lean", "--version")
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
seen = {manifest["prerequisite"]["path"]:manifest["prerequisite"]["blob"]}
for f in manifest["files"]:
    assert seen[f["prerequisite_path"]] == f["prerequisite_blob"]
    assert git("rev-parse","HEAD:"+f["target"]) == f["git_blob"]
    assert hashlib.sha256((fork/f["target"]).read_bytes()).hexdigest() == f["sha256"]
    seen[f["target"]]=f["git_blob"]
(out/"clean-tree.json").write_text(json.dumps({"source":manifest,"lean":version,"diff":diff},indent=2),encoding="utf-8")

env = dict(os.environ, OMA_FC=formal.as_posix(), OMA_CHECK_GIT_SOURCE="1", PYTHONUTF8="1")
for var in ["GITHUB_TOKEN","GH_TOKEN"]:
    env.pop(var,None)
bash = "C:/Program Files/Git/bin/bash.exe" if os.name=="nt" else shutil.which("bash")
bridge = 'pwd() { builtin pwd -W "$@"; }; python3() { command python3 -X utf8 "$@"; }; export -f pwd python3; exec "$BASH" tools/check.sh "$@"'
failed = False
for i, f in enumerate(manifest["files"][:1]):
    relative=f["target"]
    verdict_path=out/("verdict-"+str(i)+".json")
    args=[bash,"-c",bridge,"w406-stock",relative,verdict_path.as_posix()] if os.name=="nt" else [bash,"tools/check.sh",relative,verdict_path.as_posix()]
    run=subprocess.run(args,cwd=fork,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    cold=json.loads(verdict_path.read_text(encoding="utf-8")) if verdict_path.is_file() else {}
    (out/"cold-stock.stdout").write_bytes(run.stdout)
    (out/"cold-stock.stderr").write_bytes(run.stderr)
    (out/"cold-stock.json").write_text(json.dumps(cold,indent=2),encoding="utf-8")
    module="OMAReductions.R_"+Path(manifest["prerequisite"]["path"]).stem.replace(".","_")
    if run.returncode==2 and cold.get("verdict")=="fault" and cold.get("reason")=="could not build imported module "+module:
        # Complete only the stock checker's staged dependency graph, with the same sources and Lake settings.
        # The real stock checker starts afresh afterwards, including its own staging, build, Lean and audit.
        warm=subprocess.run(["lake","build",module],cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=5400)
        (out/"warm-dependency.log").write_bytes(warm.stdout)
        print("STOCK_STAGED_DEPENDENCY",module,warm.returncode,flush=True)
        warm.check_returncode()
        verdict_path.unlink()
        run=subprocess.run(args,cwd=fork,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    (out/(str(i)+".stdout")).write_bytes(run.stdout)
    (out/(str(i)+".stderr")).write_bytes(run.stderr)
    v=json.loads(verdict_path.read_text(encoding="utf-8")) if verdict_path.is_file() else {}
    accepted=run.returncode==0 and v.get("verdict")=="accepted"
    row={"file":relative,"blob":f["git_blob"],"base":manifest["clean_base"],"head":manifest["clean_commit"],"command":args,"lean":version,"exit":run.returncode,"verdict":v,"stdout":run.stdout.decode("utf-8",errors="replace"),"stderr":run.stderr.decode("utf-8",errors="replace")}
    (out/("result-"+str(i)+".json")).write_text(json.dumps(row,indent=2),encoding="utf-8")
    print("EXACT_W406_STOCK",i,relative,f["git_blob"],run.returncode,v.get("verdict"),v.get("reason"),flush=True)
    if not accepted:
        print(row["stderr"][-3500:],row["stdout"][-3500:],flush=True)
        failed=True
assert not git("status","--porcelain")
sys.exit(1 if failed else 0)
