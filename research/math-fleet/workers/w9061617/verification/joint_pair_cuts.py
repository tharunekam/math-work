"""Reproduce the W9061617 joint mathematical cut from W843's two immutable object archives."""
import argparse
from collections import defaultdict
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proof_cuts import measure, nonspace_counts

def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("sources", type=Path)
    parser.add_argument("objects", type=Path)
    args = parser.parse_args()
    known = json.loads((Path(__file__).parent / "joint-exponent-pair-cuts.json").read_text(encoding="utf-8"))
    for file, key in [(args.sources, "archive_blob"), (args.objects, "objects_blob")]:
        assert git_blob(file.read_bytes()) == known["inputs"][key]
    assert sha256(args.sources.read_bytes()).hexdigest() == known["inputs"]["archive_sha256"]
    line_cost = {}
    with ZipFile(args.sources) as archive:
        for name in archive.namelist():
            if not name.endswith(".lean"):
                continue
            text = archive.read(name).decode("utf-8")
            line_cost[name[:-5].replace("/", ".")] = (
                [len(l.encode()) for l in text.splitlines(keepends=True)], nonspace_counts(text))
    with ZipFile(args.objects) as archive:
        dependencies = defaultdict(set)
        for row in json.loads(archive.read("analysis/declarations.json")):
            dependencies[row["name"]].update(row["dependencies"])
        for kind in ("gap", "mass"):
            target = json.loads(archive.read(f"analysis/closure-{kind}.json"))
            for row in known["results"]:
                if "cuts" in row:
                    cuts = set(row["cuts"])
                else:
                    cuts = {n for n in target["kept_names"]
                            if target["resolved_spans"].get(n, {}).get("module", "").startswith(row["module_prefix"])}
                    assert len(cuts) == row["cut_count"]
                actual = measure(target, cuts, line_cost, dependencies)
                recorded = row[kind]
                assert (actual["symbols"], actual["source_bytes"], actual["nonspace_noncomment_bytes"]) == (
                    recorded["decls"], recorded["bytes"], recorded["non"]), (kind, row["name"], actual)
                print(kind, row["name"], actual["source_bytes"], actual["nonspace_noncomment_bytes"])

if __name__ == "__main__":
    main()
