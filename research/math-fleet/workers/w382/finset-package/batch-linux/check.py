"""Bind both exact submission files to their current canonical target and clean fork."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

directory = Path(__file__).resolve().parent
pins = json.loads((directory/"inputs.json").read_bytes())
result = Path("result")
result.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(["git","-C","canonical",*args],text=True).strip()
if sys.argv[1] == "bind":
    assert git("rev-parse","HEAD") == pins["fork"]
    assert git("rev-parse","HEAD^") == pins["upstream"]
    assert git("rev-parse","HEAD^{tree}") == pins["tree"]
    assert not git("status","--porcelain")
    changes = git("diff-tree","--no-commit-id","--name-status","-r","HEAD^","HEAD").splitlines()
    assert sorted(changes) == sorted("A\t"+v["path"] for v in pins["files"].values())
    for path, blob in pins["canonical_inputs"].items():
        assert git("rev-parse","HEAD:"+path) == blob, path
    for name, item in pins["files"].items():
        path = item["path"]
        assert git("rev-parse","HEAD:"+path) == item["gitblob"]
        assert hashlib.sha256((Path("canonical")/path).read_bytes()).hexdigest() == item["sha256"]
        proc = subprocess.run([sys.executable,"-I","tools/lint.py",path,"data/catalog.json"],
                              cwd="canonical",capture_output=True,check=True)
        (result/(name+"-lint.json")).write_bytes(proc.stdout)
        doc = json.loads(proc.stdout)
        assert doc["ok"] and not doc["errors"] and all(doc[f] == item[f] for f in ("file","target","type","theorem"))
    (result/"clean-tree.json").write_text(json.dumps(pins,indent=2)+"\n")
elif sys.argv[1] == "verify":
    out = {}
    for name,item in pins["files"].items():
        verdict = json.loads((result/(name+"-verdict.json")).read_bytes())
        assert (result/(name+".exit")).read_text().strip() == "0"
        assert verdict["ok"] and verdict["verdict"] == "accepted" and not verdict["errors"]
        assert all(verdict[k] == item[k] for k in ("file","target","type","theorem"))
        assert len(verdict["log"]) < 6000 and not re.search(r"(?m)^.*:\d+:\d+: (?:error|warning):",verdict["log"])
        out[name] = {"file":item["path"],"sha256":item["sha256"],"target":item["target"],
                     "theorem":item["theorem"],"exit_status":0,"verdict":verdict["verdict"]}
    print(json.dumps({"commit":pins["fork"],"base":pins["upstream"],"accepted":out},indent=2))
else:
    raise SystemExit("expected bind or verify")
