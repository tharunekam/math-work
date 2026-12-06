"""Reconstruct independently transported residue trees and verify the full byte digest."""
from hashlib import sha256
import json
from pathlib import Path
import sys


def transport(node, sign, shift, length):
    if "prime" in node:
        p = node["prime"]
        if p < 2 or len(node["children"]) != p:
            raise ValueError("invalid residue split")
        return {"prime": p, "children": [
            transport(node["children"][(sign * (r - shift)) % p], sign, shift, length) for r in range(p)
        ]}
    if node.get("type") != "weights":
        raise ValueError("invalid leaf")
    sites = sorted([sign * n + shift, w] for n, w in node["sites"])
    if any(not 1 <= n <= length or w <= 0 for n, w in sites):
        raise ValueError("invalid transported site")
    return {"type": "weights", "sites": sites}


def main():
    manifest_file, plan_file, output = map(Path, sys.argv[1:])
    manifest = json.loads(manifest_file.read_bytes())
    value = json.loads(plan_file.read_bytes())
    plan = next(row for row in value if row["cutoff"] == manifest["cutoff"]) if isinstance(value, list) else value
    if (plan["cutoff"], plan["length"]) != (manifest["cutoff"], manifest["length"]):
        raise ValueError("cutoff or length differs")
    sources = {item["label"]: item for item in manifest["representatives"]}
    if list(sources) != plan["representatives"] or len(sources) != len(manifest["representatives"]):
        raise ValueError("incorrect source representative list")
    maps = {m["target"]: m for m in plan["translations"]}
    labels = [str(b) + str(c) for b in range(3) for c in range(5)]
    if (len(maps) != len(plan["translations"]) or set(maps) & set(sources) or
        set(maps) | set(sources) != set(labels)):
        raise ValueError("the profile partition is incomplete")
    length = plan["length"]
    prefix = '{"cutoff":' + str(plan["cutoff"]) + ',"length":' + str(length) + ',"profiles":['
    staging = output.with_name(output.name + ".part")
    digest = sha256()
    with staging.open("wb") as stream:
        def write(raw):
            stream.write(raw)
            digest.update(raw)
        write(prefix.encode())
        for i, target in enumerate(labels):
            mapping = maps.get(target)
            source = mapping["source"] if mapping else target
            entry = sources[source]
            raw = (manifest_file.parent / "profiles" / (source + ".json")).read_bytes()
            if len(raw) != entry["bytes"] or sha256(raw).hexdigest() != entry["sha256"]:
                raise ValueError("incorrect source bytes: " + source)
            row = json.loads(raw)
            if row["profile"] != [0, int(source[0]), int(source[1])]:
                raise ValueError("incorrect source classes")
            if mapping:
                sign, shift = mapping["sign"], mapping["shift"]
                if sign not in {-1, 1} or not isinstance(shift, int):
                    raise ValueError("invalid affine map")
                row = {"profile": [0, int(target[0]), int(target[1])],
                       "tree": transport(row["tree"], sign, shift, length)}
            if i:
                write(b",")
            write(json.dumps(row, separators=(",", ":")).encode())
        write(b"]}\n")
    if staging.stat().st_size != manifest["expanded_bytes"] or digest.hexdigest() != manifest["expanded_sha256"]:
        raise ValueError("full transported certificate bytes differ")
    staging.replace(output)
    print(digest.hexdigest(), output)


if __name__ == "__main__":
    main()
