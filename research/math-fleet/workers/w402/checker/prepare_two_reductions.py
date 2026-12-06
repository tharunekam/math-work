"""Bind two accepted Erdős 64 reductions to their clean fork commit and exact stock verdicts."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main(worker, checkout, archive, packet):
    spec = json.loads((worker / "publication/two-reductions.json").read_bytes())
    def git(*args):
        return subprocess.check_output(["git", "-C", str(checkout), *args])
    def sha(ref):
        return git("rev-parse", "--verify", ref).decode().strip()
    if sha("HEAD") != spec["head"] or sha("HEAD^") != spec["base"] or sha("HEAD^{tree}") != spec["tree"]:
        raise ValueError("clean fork source, base or tree differs")
    files = spec["files"]
    changes = git("diff", "--name-status", "-z", "HEAD^", "HEAD").decode().split("\0")
    if (len(changes) != 5 or changes[-1] or changes[::2][:-1] != ["A", "A"]
            or set(changes[1::2]) != {f["path"] for f in files}):
        raise ValueError("clean fork commit must add exactly the two reductions")
    for item in [spec["prerequisite"], {"path":spec["stock_checker"]["p"], "sha":spec["stock_checker"]["blob"]},
                 {"path":spec["linter"]["p"], "sha":spec["linter"]["blob"]}]:
        if sha("HEAD^:"+item["path"]) != item["sha"]:
            raise ValueError("canonical parent, stock script or linter changed")
    if digest(archive.read_bytes()) != spec["original"]["sha256"]:
        raise ValueError("first stock receipt archive differs")
    packet.mkdir(parents=True, exist_ok=True)
    (packet / "files/proofs").mkdir(parents=True, exist_ok=True)
    report = []
    with zipfile.ZipFile(archive) as original:
        for i, f in enumerate(files):
            path = f["path"]
            if not path.startswith("reductions/") or f["index"] != i:
                raise ValueError("reduction ordering or path differs")
            raw = (worker / f["source"]).read_bytes()
            if (git("show", "HEAD:"+path) != raw or (checkout / path).read_bytes() != raw or len(raw) != f["bytes"]
                    or digest(raw) != f["sha256"] or sha("HEAD:"+path) != f["blob"]):
                raise ValueError("committed reduction differs from its verified original: "+path)
            target = packet / "files" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            stem = Path(path).stem
            receipt = original.read(stem+"-verdict.json")
            d = json.loads(receipt)
            expected_pre = files[i-1]["path"] if i else spec["prerequisite"]["path"]
            if (d["file"] != path or d["type"] != "reduction" or d["verdict"] != "accepted" or d["ok"] is not True
                    or d["errors"] or d["prerequisite"] != expected_pre
                    or original.read(stem+"-checker.exit").strip() != b"0"
                    or original.read(stem+"-command.txt").decode().strip() != f"bash /repo/tools/check.sh {path} /out/verdict.json"):
                raise ValueError("original isolated verdict or its prerequisite differs: "+path)
            (packet / (stem+"-original.json")).write_bytes(receipt)
            report.append({"path":path,"blob":f["blob"],"source_sha256":f["sha256"],
                           "receipt_sha256":digest(receipt),"receipt_base64":base64.b64encode(receipt).decode()})
    (packet/"pair.txt").write_text("".join(f["path"]+"\n" for f in files), encoding="utf-8")
    (packet/"sha256.txt").write_text("".join(f["sha256"]+"  "+f["path"]+"\n" for f in files), encoding="utf-8")
    print("W402_ORIGINAL_REDUCTIONS "+json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker","checkout","archive","packet"]:
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    main(**vars(parser.parse_args()))
