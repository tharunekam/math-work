"""Replay and retain the unmodified upstream commit checker for the bounded-band proof."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("pilot", ROOT.parent/"meissel"/"check_anchor.py")
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
env = os.environ
m = json.loads((ROOT/"size-and-scope.json").read_text())
target = m["target"]
out = pilot.results
ws = pilot.canon
bc = Path(env["BC"])
commit = (out/"clean-commit.txt").read_text().strip()
command = ["bash","tools/batch_check.sh","commit",str(bc/"target"),"w854-bounded-bands",commit]
def validate():
    data = (ROOT/target).read_bytes()
    git = lambda *args: pilot.git(ws,*args)
    assert len(data) == m["utf8_bytes"] <= m["limit_bytes"]
    assert hashlib.sha256(data).hexdigest() == m["source_sha256"]
    assert git("rev-parse","HEAD") == git("rev-parse",commit+"^") == m["canonical"]
    assert git("diff","--name-status",m["canonical"],commit) == "A\t"+target
    oid = git("rev-parse",commit+":"+target)
    assert oid == hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert not (ws/target).exists()
    return {"target":target,"source_path":(ROOT/target).relative_to(pilot.repo).as_posix(),
        "source_sha256":m["source_sha256"],"source_git":oid,"bytes":len(data),"candidate":commit,
        "candidate_tree":git("rev-parse",commit+"^{tree}"),"base_tree":git("rev-parse","HEAD^{tree}"),
        "commands":command,"scripts":{name:git("rev-parse","HEAD:tools/"+name) for name in
        ("check.sh","batch_check.sh","lint.py","proof_checkout.py")},"memory_scope":env["CHECK_MEM"]}
proof = validate()
mode = sys.argv[1]
if mode == "precheck":
    pilot.preserve("bounded-bands-precheck",{"proof":proof})
elif mode == "check":
    with (out/"batch.stdout").open("wb") as stdout, (out/"batch.stderr").open("wb") as stderr:
        rc = subprocess.run(command,cwd=ws,stdout=stdout,stderr=stderr,check=False).returncode
    for path in [*(bc/"target"/n for n in ("verdict.json","sandbox.log","lint.log","lint.json","diff.txt","file")),bc/"cap.ok",bc/"cap.no"]:
        if path.is_file():
            (out/path.name).write_bytes(path.read_bytes())
    (out/"batch.exit").write_text(str(rc)+"\n")
    verdict = json.loads((out/"verdict.json").read_text()) if (out/"verdict.json").is_file() else {}
    sys.exit(0 if rc == 0 and verdict.get("verdict")=="accepted" and verdict.get("ok") else 1)
elif mode == "finish":
    keep = {p.name:p.read_text(encoding="utf8",errors="replace") for p in out.iterdir()
            if p.is_file() and p.name not in {"cache.log"} and p.stat().st_size<1000000}
    pilot.preserve("bounded-bands-stock",{"proof":proof,"files":keep})
else:
    raise ValueError(mode)
