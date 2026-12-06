"""Replay the original W854 direct proof under the canonical commit-mode resource scope."""
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("pilot", ROOT/"rank/meissel/check_anchor.py")
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
OUT = pilot.results
WS = pilot.canon
BATCH = Path(os.environ["BC"])
TARGET = os.environ["PROOF"]
COMMAND = ["bash","tools/batch_check.sh","commit",str(BATCH/"target"),"w854-forward-direct",
           (OUT/"clean-commit.txt").read_text().strip()]


def inputs():
    def git(*args):
        return subprocess.check_output(["git","-C",str(WS),*args],text=True).strip()
    base,commit=os.environ["BASE"],COMMAND[-1]
    assert git("rev-parse","HEAD")==base==git("rev-parse",commit+"^")
    assert git("diff","--name-status",base,commit)=="A\t"+TARGET
    assert not (WS/TARGET).exists()
    assert git("rev-parse",commit+":"+TARGET)=="34b830a73e4fe3b30af0ea3a93223987efdfca32"
    scripts={name:git("rev-parse",base+":tools/"+name) for name in ("batch_check.sh","check.sh","lint.py","proof_checkout.py")}
    source=(ROOT/TARGET).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()==git("rev-parse",commit+":"+TARGET)
    return {"source_path":(Path("research/math-fleet/workers/w854")/TARGET).as_posix(),
            "target":TARGET,"bytes":len(source),"source_git":git("rev-parse",commit+":"+TARGET),
            "source_sha256":hashlib.sha256(source).hexdigest(),"base":base,"parent_tree":git("rev-parse",base+"^{tree}"),
            "candidate":commit,"candidate_tree":git("rev-parse",commit+"^{tree}"),"commands":COMMAND,
            "scripts":scripts,"environment":{s:os.environ[s] for s in ("OMA_FC","ELAN_HOME","BC","WS","CHECK_MEM")}}


def files():
    return {p.name:p.read_text(encoding="utf-8",errors="replace") for p in OUT.iterdir()
            if p.is_file() and p.name not in {"cache.log"} and not p.name.endswith("-bounded-direct-precheck.json")}


def precheck():
    pilot.preserve("bounded-direct-precheck",{"proof":inputs(),"files":files()})


def check():
    prepared=inputs()
    started=datetime.now(timezone.utc).isoformat()
    print(json.dumps({"command":COMMAND,"started":started}),flush=True)
    with (OUT/"batch.stdout").open("wb") as out,(OUT/"batch.stderr").open("wb") as err:
        result=subprocess.run(COMMAND,cwd=WS,stdout=out,stderr=err,check=False)
    resultdir=BATCH/"target"
    for path in [*(resultdir/n for n in ("verdict.json","sandbox.log","lint.log","lint.json","diff.txt","file")),
                 BATCH/"cap.ok",BATCH/"cap.no"]:
        if path.exists():
            (OUT/path.name).write_bytes(path.read_bytes())
    verdict_file=OUT/"verdict.json"
    verdict=json.loads(verdict_file.read_text()) if verdict_file.exists() else None
    good=result.returncode==0 and verdict is not None and verdict.get("verdict")=="accepted"
    (OUT/"bounded-outcome.json").write_text(json.dumps({"exit":result.returncode,"verdict":verdict,
        "started":started,"finished":datetime.now(timezone.utc).isoformat(),"accepted":good})+"\n")
    return good


def finish():
    pilot.preserve("bounded-direct-stock",{"proof":inputs(),"files":files()})


if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="precheck": precheck()
    elif mode=="check": sys.exit(0 if check() else 1)
    elif mode=="finish": finish()
    else: raise ValueError(mode)
