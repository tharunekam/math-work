"""Stage each exact registered proof on the signed W382 reduction and invoke the stock checker."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
CANON = ROOT / "canonical"
EVIDENCE = ROOT / "evidence"
OUT = ROOT / "intel-stock"
FORMAL = ROOT / "formal"
BASE = "8efada26c95746a7b8000cf1a1aaf6d04a1c5a26"
PARENT_PATH = "reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.lean"
PARENT_BLOB = "3b59b346475abbc0aa7ffd69e3e9ae0b82904893"
ANCESTOR = "reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.lean"


def git(*args, cwd=CANON, env=None, data=None):
    return subprocess.check_output(["git",*args],cwd=cwd,env=env,input=data).decode().strip()


def make_source_commit(parent, path, source, expected, key):
    if git("hash-object","-w","--stdin",data=source) != expected:
        raise ValueError("wrong source bytes: "+path)
    index = Path(os.environ["RUNNER_TEMP"]) / ("w382-intel-index-"+key)
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree",parent,env=env)
    git("update-index","--add","--cacheinfo","100644,"+expected+","+path,env=env)
    tree = git("write-tree",env=env)
    commit = git("-c","user.name=Stock checker","-c","user.email=checker@localhost","commit-tree",
                 tree,"-p",parent,"-m","Verify the registered source at "+path)
    if git("diff","--name-only",parent,commit)!=path:
        raise ValueError("unexpected source tree delta")
    git("reset","--hard",commit)
    return commit


def prepare():
    assert git("rev-parse","HEAD")==BASE
    assert git("rev-parse",BASE+":tools/check.sh")=="811104a5e4640936c6756b6af84cebb84c13f9bc"
    assert git("rev-parse",BASE+":"+ANCESTOR)=="ffe387a2847c98ca4565cea7325f28a89b393824"
    actual = git("ls-tree",BASE,"--",PARENT_PATH)
    if actual:
        assert git("rev-parse",BASE+":"+PARENT_PATH)==PARENT_BLOB
        parent=BASE
    else:
        source=(ROOT/"signed"/PARENT_PATH).read_bytes()
        parent=make_source_commit(BASE,PARENT_PATH,source,PARENT_BLOB,"parent")
    record={"base":BASE,"parent_commit":parent,"parent_path":PARENT_PATH,"parent_blob":PARENT_BLOB,
            "signed_receipt":"https://lefttosolve.com/r/61614",
            "checker":git("rev-parse",BASE+":tools/check.sh"),"linter":git("rev-parse",BASE+":tools/lint.py")}
    (OUT/"parent.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record,sort_keys=True))


def run_case(key):
    need=json.loads((OUT/"needed.json").read_text())
    selected=[x for x in need if x["key"]==key]
    if not selected:
        print("Earlier stock receipt retained for "+key)
        return 0
    row,=selected
    out=OUT/key
    out.mkdir()
    parent=json.loads((OUT/"parent.json").read_text())["parent_commit"]
    if git("ls-tree",BASE,"--",row["path"]):
        print("The canonical base already carries "+row["path"])
        return 0
    source=(EVIDENCE/row["source"]).read_bytes()
    commit=make_source_commit(parent,row["path"],source,row["blob"],key)
    assert (CANON/row["path"]).read_bytes()==source
    (out/"submitted.lean").write_bytes(source)
    env=dict(os.environ,OMA_CHECK_GIT_SOURCE="1",OMA_FC=str(FORMAL),PYTHONUTF8="1")
    commands=([sys.executable,"-I","tools/proof_checkout.py",row["path"]],
              [sys.executable,"-I","tools/lint.py",row["path"],"data/catalog.json"],
              ["docker","run","--rm","--network","none","--read-only","--cap-drop","ALL",
               "--security-opt","no-new-privileges","--pids-limit","512",
               "--user",f"{os.getuid()}:{os.getgid()}","--tmpfs","/tmp:rw,nosuid,nodev,size=2g,mode=1777",
               "-v","/usr:/usr:ro","-v","/etc/ld.so.cache:/etc/ld.so.cache:ro",
               "-v",f"{os.environ['LEAN_DIST']}:{os.environ['LEAN_DIST']}:ro",
               "-v",f"{CANON}:/repo:ro","-v",f"{FORMAL}:{FORMAL}:rw","-v",f"{out}:{out}:rw",
               "-e","LANG=C.UTF-8","-e","OMA_CHECK_GIT_SOURCE=1","-e",f"OMA_FC={FORMAL}",
               "-e",f"PATH={os.environ['LEAN_DIST']}/bin:/usr/bin:/bin",
               "-w","/repo","w382-linux-stock:local","bash","/repo/tools/check.sh",row["path"],str(out/"verdict.json")])
    transcript={"base":BASE,"signed_parent":parent,"child":commit,"blob":row["blob"],
                "sha256":hashlib.sha256(source).hexdigest(),"file":row["path"],"target":row["target"],
                "toolchain":subprocess.check_output(["lean","--version"],cwd=FORMAL,text=True).strip(),
                "workflow_head":os.environ["GITHUB_SHA"],"commands":[]}
    for tag,command in zip(("checkout","lint","checker"),commands,strict=True):
        with (out/(tag+".stdout")).open("wb") as stdout,(out/(tag+".stderr")).open("wb") as stderr:
            try:
                call=subprocess.run(command,cwd=CANON,env=env,stdout=stdout,stderr=stderr,timeout=3100)
                rc=call.returncode
            except subprocess.TimeoutExpired:
                rc=124
        transcript["commands"].append({"cwd":str(CANON),"command":command,"exit":rc})
        (out/"transcript.json").write_text(json.dumps(transcript,indent=2)+"\n")
        if rc:
            print(tag+" exit "+str(rc))
            print((out/(tag+".stderr")).read_text(errors="replace")[-7000:])
            if (out/"verdict.json").is_file():
                print((out/"verdict.json").read_text(errors="replace")[-5500:])
            return 1
    verdict=json.loads((out/"verdict.json").read_text())
    assert verdict["file"]==row["path"] and verdict["target"]==row["target"]
    assert verdict["theorem"]=="OMA.solution" and verdict["ok"] is True and verdict["errors"]==[]
    assert verdict["verdict"]=="accepted"
    summary=re.split(r"^OMA_AUDIT_[a-f0-9]+$",verdict.get("log",""),flags=re.M)[-1]
    audit=re.findall(r"^\'OMA\.solution\' depends on axioms:\s*\[([^\]]*)\]",summary,re.M)
    if audit:
        assert len(audit)==1 and {a.strip() for a in audit[0].split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"}
    else:
        assert "\'OMA.solution\' does not depend on any axioms" in summary
    print("W382_CURRENT_LINUX_STOCK_ACCEPTED",json.dumps({"case":key,"commit":commit,"file":row["path"],"target":row["target"]}))
    return 0

if __name__=="__main__":
    if sys.argv[1]=="prepare":
        prepare()
    else:
        sys.exit(run_case(sys.argv[1]))
