"""Stage the complete geometric case tree and run canonical lint against every generated file."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main(worker, canonical, packet, growth=False):
    manifest = json.loads((packet/"manifest.json").read_bytes())
    name = "self-contained-packet.json" if growth else "verified-stock-packet.json"
    original = json.loads((worker/"checker"/name).read_bytes())
    rows, limit, cases = (12272, 1200, 33) if growth else (71134, 1800, 161)
    if (manifest["canonical"] != original["canonical"] or manifest["rows"] != rows
            or manifest["maximum"] > limit or len(manifest["files"]) != cases):
        raise ValueError("wrong theorem or graph row budget")
    def oid(name):
        return subprocess.check_output(["git","rev-parse","--verify",name],cwd=canonical).decode().strip()
    if oid("HEAD") != manifest["canonical"]:
        raise ValueError("incorrect canonical checkout")
    for row in original["checked_paths"][:3]:
        if oid("HEAD:"+row["p"]) != row["blob"]:
            raise ValueError("canonical prerequisite changed")
    files = manifest["files"]
    seen = set()
    for f in files:
        path = f["path"]
        if path in seen or not path.endswith(".lean") or not path.startswith(("reductions/Erdos64.","proofs/Erdos64.")):
            raise ValueError("unexpected submission path")
        seen.add(path)
        raw = (packet/"files"/path).read_bytes()
        if len(raw)!=f["bytes"] or len(raw)>512*1024 or hashlib.sha256(raw).hexdigest()!=f["sha256"]:
            raise ValueError("source identity changed at "+path)
        out = canonical/path
        if out.exists():
            raise ValueError("a generated target is already present at "+path)
        out.parent.mkdir(exist_ok=True,parents=True)
        out.write_bytes(raw)
    dest = packet/"lint"
    dest.mkdir(exist_ok=True)
    for f in files:
        cmd = [sys.executable,"-I","-X","utf8","tools/lint.py",f["path"],"data/catalog.json"]
        checked = subprocess.run(cmd,capture_output=True,cwd=canonical)
        (dest/(Path(f["path"]).name+".json")).write_bytes(checked.stdout)
        (dest/(Path(f["path"]).name+".stderr")).write_bytes(checked.stderr)
        if checked.returncode or not json.loads(checked.stdout)["ok"]:
            print(checked.stdout.decode(errors="replace"),flush=True)
            raise ValueError("canonical linter rejected "+f["path"])
    print("W402_BUDGET_LINT "+json.dumps({"files":len(files),"rows":manifest["rows"],
          "maximum":manifest["maximum"],"accepted":len(files)}),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("worker","canonical","packet"):
        parser.add_argument(name,type=lambda p: Path(p).resolve())
    parser.add_argument("--growth", action="store_true")
    main(**vars(parser.parse_args()))
