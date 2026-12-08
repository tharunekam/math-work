"""Validate the proposed reducer and then its exact high-rank child on canonical sources."""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FLEET = HERE.parent
spec = importlib.util.spec_from_file_location("w382_original", FLEET/"packed-visit/check-registered-current-linux.py")
original = importlib.util.module_from_spec(spec)
spec.loader.exec_module(original)
specs = json.loads((HERE/"stock-inputs.json").read_bytes())
original.BASE = specs["base"]
out = original.OUT
out.mkdir(exist_ok=True)

def materialize(index):
    row = specs["cases"][index]
    path = row["path"]
    previous = json.loads((out/"parent.json").read_bytes())["parent_commit"]
    if index:
        previous = json.loads((out/"stage-reducer.json").read_bytes())["commit"]
    source = (HERE/path).read_bytes()
    assert original.git("hash-object","--stdin",data=source)==row["blob"]
    assert original.git("rev-parse","HEAD:tools/lint.py")=="1de1860775096b64aa201a05483e73a5b8309d61"
    assert not original.git("ls-tree",original.BASE,"--",path)
    commit = original.make_source_commit(previous,path,source,row["blob"],row["key"])
    record={"base":original.BASE,"parent":previous,"commit":commit,"file":path,"blob":row["blob"],
            "source_sha256":original.hashlib.sha256(source).hexdigest(),"bytes":len(source)}
    (out/("stage-"+row["key"]+".json")).write_text(json.dumps(record,indent=2)+"\n")
    return row, record

def lint(index):
    row, stage = materialize(index)
    command=[sys.executable,"-I","tools/lint.py",row["path"],"data/catalog.json"]
    result=subprocess.run(command,cwd=original.CANON,capture_output=True)
    (out/(row["key"]+"-lint.stdout")).write_bytes(result.stdout)
    (out/(row["key"]+"-lint.stderr")).write_bytes(result.stderr)
    print("END_RANK_LINT",row["key"],result.returncode,result.stdout.decode(errors="replace"),flush=True)
    assert result.returncode==0
    received=json.loads(result.stdout)
    assert received["ok"] and not received["errors"] and received["theorem"]==row["theorem"]
    if index==0:
        assert len(received["hypotheses"])==3
    return stage

def check(index):
    row=specs["cases"][index]
    stage=json.loads((out/("stage-"+row["key"]+".json")).read_bytes())
    original.git("reset","--hard",stage["commit"])
    assert original.git("rev-parse","HEAD:"+row["path"])==row["blob"]
    folder=out/row["key"];folder.mkdir(exist_ok=True)
    command=["docker","run","--rm","--network","none","--read-only","--cap-drop","ALL",
      "--security-opt","no-new-privileges","--pids-limit","512","--user",f"{os.getuid()}:{os.getgid()}",
      "--tmpfs","/tmp:rw,nosuid,nodev,size=2g,mode=1777","-v","/usr:/usr:ro","-v","/etc/ld.so.cache:/etc/ld.so.cache:ro",
      "-v",f"{os.environ['LEAN_DIST']}:{os.environ['LEAN_DIST']}:ro","-v",f"{original.CANON}:/repo:ro",
      "-v",f"{original.FORMAL}:{original.FORMAL}:rw","-v",f"{folder}:{folder}:rw","-e","LANG=C.UTF-8",
      "-e","OMA_CHECK_GIT_SOURCE=1","-e",f"OMA_FC={original.FORMAL}",
      "-e",f"PATH={os.environ['LEAN_DIST']}/bin:/usr/bin:/bin","-w","/repo","w382-linux-stock:local",
      "bash","/repo/tools/check.sh",row["path"],str(folder/"verdict.json")]
    with (folder/"checker.stdout").open("wb") as stdout, (folder/"checker.stderr").open("wb") as stderr:
        result=subprocess.run(command,stdout=stdout,stderr=stderr,timeout=3100)
    version=subprocess.check_output(["lean","--version"],cwd=original.FORMAL,text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    record={**stage,"command":command,"exit":result.returncode,"version":version,"workflow_head":os.environ["GITHUB_SHA"]}
    (folder/"execution.json").write_text(json.dumps(record,indent=2)+"\n")
    print("END_RANK_CHECK",row["key"],json.dumps(record),flush=True)
    print((folder/"checker.stderr").read_text(errors="replace")[-5000:],flush=True)
    assert (folder/"verdict.json").is_file()
    receipt=json.loads((folder/"verdict.json").read_bytes())
    print("END_RANK_VERDICT",row["key"],json.dumps(receipt,ensure_ascii=True),flush=True)
    assert result.returncode==0 and receipt["ok"] and receipt["verdict"]=="accepted" and not receipt["errors"]
    assert receipt["file"]==row["path"] and receipt["target"]==row["target"] and receipt["theorem"]==row["theorem"]
    if not index:
        assert len(receipt["hypotheses"])==3
    # The unmodified checker audits each declaration. Preserve its original complete output with the transcript.

mode=sys.argv[1]
if mode=="stage":
    original.prepare()
    lint(0);lint(1)
    original.git("reset","--hard",json.loads((out/"parent.json").read_bytes())["parent_commit"])
elif mode=="reducer":check(0)
elif mode=="child":check(1)
else:raise ValueError(mode)
