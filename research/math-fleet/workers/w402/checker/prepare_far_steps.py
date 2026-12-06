"""Validate the exact fork tree and the canonical prerequisites of three distance proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main(worker, canonical, packet):
    spec = json.loads((worker/"publication/far-steps.json").read_bytes())
    files = spec["files"]
    def git(*args):
        return subprocess.check_output(["git","-C",str(canonical),*args])
    def object_id(revision):
        return git("rev-parse", "--verify", revision).decode().strip()
    if (object_id("HEAD") != spec["head"] or object_id("HEAD^") != spec["base"]
            or object_id("HEAD^{tree}") != spec["tree"]):
        raise ValueError("unrecognized clean fork commit")
    changes = git("diff", "--name-status", "-z", "HEAD^", "HEAD").decode().split("\0")
    if (changes.pop() != "" or changes[::2] != ["A"]*6
            or set(changes[1::2]) != {f["path"] for f in files}):
        raise ValueError("fork commit must add exactly three reductions and three proofs")
    if [f["distance"] for f in files[3:]] != [7,8,9] or [f["rows"] for f in files[3:]] != [1425,653,251]:
        raise ValueError("the three complete original distance case counts changed")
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
    (packet/"far.txt").write_text("".join(f["path"]+"\n" for f in [files[2],files[5],files[4],files[3]]), encoding="utf-8")
    print("W402_FAR_STEPS "+json.dumps({"base":spec["base"],"head":spec["head"],"files":files}), flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ["worker","canonical","packet"]:
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    main(**vars(parser.parse_args()))
