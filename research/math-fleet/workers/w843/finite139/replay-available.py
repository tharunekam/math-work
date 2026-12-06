"""Independently check every explicit transported bucket represented by a supplied proof directory."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def script(name, filename):
    spec = spec_from_file_location(name, HERE / filename)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    directory = Path(sys.argv[1])
    trans = script("expand", "expand-all.py").transformed
    verify = script("integer", "integer-seven.py").verify_piece
    plan = json.loads((HERE / "alignment-seven.json").read_bytes())
    edges = {row["target"]: row for row in plan["transports"]}
    complete, pending = {}, {}
    for b in range(3):
        for c in range(5):
            for r in range(7):
                target = f"{b}-{c}-{r}"
                edge = edges.get(target)
                source = edge["source"] if edge else target
                i, j, k = source.split("-")
                path = directory / (i + j + "-" + k + ".json")
                if not path.is_file():
                    pending[target] = source
                    continue
                raw = path.read_bytes()
                root = json.loads(raw)
                if root["profile"] != [0, int(i), int(j), int(k)]:
                    raise ValueError("incorrect input residue")
                sign, shift = (edge["sign"], edge["shift"]) if edge else (1, 0)
                tree = trans(root["tree"], sign, shift) if edge else root["tree"]
                row = {"cutoff":139,"length":414,"profile":[0,b,c,r],"tree":tree}
                stats = verify(row, [0,b,c,r])
                data = (json.dumps(row, separators=(",", ":")) + "\n").encode()
                complete[target] = {"source": source, "source_sha256": sha256(raw).hexdigest(), "sign": sign,
                    "shift": shift, "transformed_sha256": sha256(data).hexdigest(), "bytes": len(data),
                    "leaves": stats["leaves"], "least_margin": stats["least_margin"], "splits":stats["splits"],
                    "weighted_sites":stats["weighted_sites"]}
    print(json.dumps({"cutoff":139,"width":414,"complete_explicit_buckets":len(complete),"total_buckets":105,
                      "total_checked_leaf_occurrences":sum(q["leaves"] for q in complete.values()),
                      "completed":complete,"pending":pending},indent=2))


if __name__ == "__main__":
    main()
