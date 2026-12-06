"""Check the clean eleven-file bounded graph theorem, its prerequisite graph, and every submitted byte."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def validate(worker, canonical, packet):
    spec = json.loads((worker/"publication/all-distances.json").read_bytes())
    rows = spec["rows"]
    groups = spec["groups"]
    parents = spec["prerequisites"]

    def git(*args):
        return subprocess.check_output(["git","-C",str(canonical),*args])

    def oid(ref):
        return git("rev-parse","--verify",ref).decode("ascii").strip()

    if (oid("HEAD"),oid("HEAD^"),oid("HEAD^{tree}")) != (spec["head"],spec["base"],spec["tree"]):
        raise ValueError("wrong clean fork commit, base or tree")
    if (len(rows) != 11 or len(parents) != 11 or len({r["path"] for r in rows}) != 11
            or sorted(i for indices in groups.values() for i in indices) != list(range(11))):
        raise ValueError("incomplete whole-theorem partition")
    changes = git("diff","--name-status","-z","HEAD^","HEAD").decode().split("\0")
    if changes.pop() != "" or changes[::2] != ["A"]*11 or set(changes[1::2]) != {r["path"] for r in rows}:
        raise ValueError("expected exactly eleven added Lean files")
    for path,blob in [(spec["root"]["path"],spec["root"]["sha"]),
                      (spec["checker"]["p"],spec["checker"]["blob"]),
                      (spec["linter"]["p"],spec["linter"]["blob"])]:
        if oid("HEAD^:"+path) != blob:
            raise ValueError("canonical prerequisite or checker changed: "+path)
    packet.mkdir(parents=True,exist_ok=True)
    seen = {spec["root"]["path"]}
    for i,row in enumerate(rows):
        path = row["path"]
        raw = (worker/row["source"]).read_bytes()
        if (len(raw) != row["bytes"] or len(raw) > 512*1024 or hashlib.sha256(raw).hexdigest() != row["sha256"]
                or (canonical/path).read_bytes() != raw or oid("HEAD:"+path) != row["blob"]):
            raise ValueError("registered source differs at "+path)
        result = subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],
                                cwd=canonical,capture_output=True)
        (packet/(Path(path).stem+"-lint.json")).write_bytes(result.stdout)
        result.check_returncode()
        lint = json.loads(result.stdout)
        if lint.get("ok") is not True or lint["file"] != path or lint.get("prerequisite") != parents[i] or parents[i] not in seen:
            raise ValueError("canonical linter disagrees with the prerequisite chain for "+path)
        dest = packet/"files"/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
        seen.add(path)
    (packet/"sha256.txt").write_text("".join(r["sha256"]+"  "+r["path"]+"\n" for r in rows),encoding="utf-8")
    for name,indices in groups.items():
        (packet/(name+".txt")).write_text("".join(rows[i]["path"]+"\n" for i in indices),encoding="utf-8")
    print("W402_ELEVEN_FILE_TREE "+json.dumps({"head":spec["head"],"base":spec["base"],
          "tree":spec["tree"],"paths":[r["path"] for r in rows],"groups":groups}),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ["worker","canonical","packet"]:
        parser.add_argument(arg,type=Path)
    validate(**vars(parser.parse_args()))
