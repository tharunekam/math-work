"""Check the seven original files of the bounded marked-graph theorem against their exact clean fork commit."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main(worker, canonical, packet):
    spec = json.loads((worker/"publication/marked-graph-proof.json").read_bytes())
    files = spec["files"]
    def git(*args):
        return subprocess.check_output(["git","-C",str(canonical),*args])
    def object_id(revision):
        return git("rev-parse", "--verify", revision).decode().strip()
    if (object_id("HEAD") != spec["head"] or object_id("HEAD^") != spec["base"]
            or object_id("HEAD^{tree}") != spec["tree"]):
        raise ValueError("unrecognized clean fork commit")
    changes = git("diff", "--name-status", "-z", "HEAD^", "HEAD").decode().split("\0")
    if (changes.pop() != "" or changes[::2] != ["A"]*len(spec["additions"])
            or set(changes[1::2]) != set(spec["additions"])):
        raise ValueError("fork commit differs from the registered minimal additions")
    if len(files) != 7 or [f["distance"] for f in files[2:]] != [2,3,4,5,6]:
        raise ValueError("incomplete registered theorem")
    if [f["rows"] for f in files[2:]] != [3218,3203,3267,2609,1884]:
        raise ValueError("a finite graph census changed")
    if sum(f["extensions"] for f in files[2:]) != 224385:
        raise ValueError("a finite branch is absent")
    for name,oid in [(spec["parent"]["path"],spec["parent"]["sha"]),
                     (spec["checker"]["p"],spec["checker"]["blob"]),
                     (spec["linter"]["p"],spec["linter"]["blob"])]:
        if object_id("HEAD^:"+name) != oid:
            raise ValueError("original checker or registered parent changed: "+name)
    packet.mkdir(exist_ok=True, parents=True)
    for i,f in enumerate(files):
        path = f["path"]
        if i != f["index"] or f["bytes"] > 512*1024:
            raise ValueError("invalid file index or size")
        raw = (worker / f["source"]).read_bytes()
        if (len(raw) != f["bytes"] or hashlib.sha256(raw).hexdigest() != f["sha256"]
                or object_id("HEAD:"+path) != f["blob"] or (canonical/path).read_bytes() != raw):
            raise ValueError("worker, fork and manifest disagree: "+path)
        target = packet / "files" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        lint = subprocess.run([sys.executable, "-I", "-X", "utf8", "tools/lint.py",path,"data/catalog.json"],
                              cwd=canonical,capture_output=True)
        lint.check_returncode()
        linter = json.loads(lint.stdout)
        if linter["ok"] is not True or linter["file"] != path:
            raise ValueError("official linter rejected "+path)
        (packet/(Path(path).stem+"-lint.json")).write_bytes(lint.stdout)
    (packet/"sha256.txt").write_text("".join(f["sha256"]+"  "+f["path"]+"\n" for f in files), encoding="utf-8")
    for f in files[5:]:
        (packet/("shell"+str(f["distance"])+".txt")).write_text(f["path"]+"\n",encoding="utf-8")
    print("W402_MARKED_GRAPH "+json.dumps({"base":spec["base"],"head":spec["head"],"files":files}),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ["worker","canonical","packet"]:
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    main(**vars(parser.parse_args()))
