"""Expand the eighteen source trees into the original fifteen-profile checker format."""
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def transformed(node, sign, shift):
    if node.get("type") == "weights":
        sites = sorted((sign * n + shift, w) for n, w in node["sites"])
        return {"type": "weights", "sites": sites}
    p = node["prime"]
    if len(node["children"]) != p:
        raise ValueError("incomplete original case split")
    return {"prime": p, "children": [
        transformed(node["children"][(sign * (r - shift)) % p], sign, shift) for r in range(p)
    ]}


def expand(sources, manifest, destination):
    plan = json.loads((HERE / "alignment-seven.json").read_bytes())
    if (plan["profiles"], len(plan["representatives"]), len(plan["transports"])) != (105, 18, 87):
        raise ValueError("unexpected fixed-prime partition")
    records = manifest["explicit_source_classes"]
    if [row["phase"] for row in records] != plan["representatives"]:
        raise ValueError("source manifest does not match the complete affine partition")
    trees = {}
    for row in records:
        b, c, r = map(int, row["phase"].split("-"))
        if row["file"] != f"{b}{c}-{r}.json":
            raise ValueError("unexpected certificate path")
        raw = (sources / row["file"]).read_bytes()
        if len(raw) != row["bytes"] or sha256(raw).hexdigest() != row["sha256"]:
            raise ValueError("input digest differs")
        data = json.loads(raw)
        if (data["cutoff"], data["length"], data["profile"]) != (139, 414, [0, b, c, r]):
            raise ValueError("different source bucket")
        trees[row["phase"]] = data["tree"]
    edges = {z["target"]: z for z in plan["transports"]}
    represented = set()
    digest = sha256()
    byte_count = 0
    with destination.open("wb") as out:
        def write(raw):
            nonlocal byte_count
            out.write(raw)
            digest.update(raw)
            byte_count += len(raw)

        write(b'{"cutoff":139,"length":414,"profiles":[')
        for b in range(3):
            for c in range(5):
                if b or c:
                    write(b",")
                children = []
                for r in range(7):
                    key = f"{b}-{c}-{r}"
                    if key in trees:
                        children.append(trees[key])
                    else:
                        action = edges[key]
                        children.append(transformed(trees[action["source"]], action["sign"], action["shift"]))
                    represented.add(key)
                record = {"profile": [0, b, c], "tree": {"prime": 7, "children": children}}
                write(json.dumps(record, separators=(",", ":")).encode())
        write(b"]}\n")
    if len(represented) != 105:
        raise ValueError("incomplete expansion")
    return {"cutoff": 139, "width": 414, "explicit_sources": len(records), "expanded_buckets": len(represented),
            "profiles": 15, "sha256": digest.hexdigest(), "bytes": byte_count}


if __name__ == "__main__":
    sources, manifest, out = map(Path, sys.argv[1:])
    print(json.dumps(expand(sources, json.loads(manifest.read_bytes()), out), indent=2))
