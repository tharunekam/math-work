"""Extract complete theorem dependencies from the generated Mathlib fixture."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
FULL = HERE / "fixture" / "HierarchicalCap512Fixture.lean"
PLAN = HERE.parent / "HIERARCHICAL-PARTITIONS.json"
NAMESPACE = "Erdos1052ChargeCertificate"
MARKER = re.compile(r"^private def dependencies(\d+) : ChargeAnchorTree :=", re.M)


def source_parts(source):
    end = source.rindex(f"\n\nend {NAMESPACE}\n")
    matches = list(MARKER.finditer(source[:end]))
    assert len(matches) == 55
    blocks = {}
    for i, match in enumerate(matches):
        right = matches[i + 1].start() if i + 1 < len(matches) else end
        blocks[int(match.group(1))] = source[match.start():right].rstrip()
    return source[:matches[0].start()], blocks


def extract(ids):
    source = FULL.read_text()
    metadata = json.loads((HERE / "GENERATION-both.json").read_text())
    original = next(row for row in metadata["emitted"] if row["mode"] == "fixture")
    assert sha256(source.encode()).hexdigest() == original["sha256"]
    assert sha256(PLAN.read_bytes()).hexdigest() == metadata["plan_sha256"]
    parts = next(p for p in json.loads(PLAN.read_bytes())["partitions"] if p["cap"] == 512)
    records = parts["components_in_dependency_first_order"]
    deps = {r["anchor_preorder_id"]: r["immediate_dependency_ids_in_replay_order"] for r in records}
    if set(ids) - deps.keys():
        raise ValueError(f"Unknown component IDs: {sorted(set(ids) - deps.keys())}")
    prefix, blocks = source_parts(source)
    assert list(blocks) == list(deps)
    selected = set()

    def include(i):
        if i in selected:
            return
        for dep in deps[i]:
            include(dep)
        selected.add(i)

    for i in ids:
        include(i)
    order = [i for i in blocks if i in selected]
    if 0 in selected:
        assert len(order) == 55
        return source, order
    chunks = [prefix.rstrip(), *(blocks[i] for i in order)]
    chunks.append("#print axioms replayWithCache_sound")
    for i in dict.fromkeys(ids):
        chunks.append(f"#print axioms componentCheck{i}\n#print axioms storedAnchor{i}")
    chunks.append(f"end {NAMESPACE}")
    result = "\n\n".join(chunks) + "\n"
    assert len(MARKER.findall(result)) == len(order)
    assert "theorem OMA.solution" not in result
    return result, order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--component", type=int, action="append", default=[],
                        help="Select an anchor and all prerequisites. Without a component, emit only the generic foundation.")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.resolve() == FULL.resolve():
        parser.error("Use a separate output path for the diagnostic fixture.")
    source, chosen = extract(args.component)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(source)
    print(json.dumps({"path": str(args.output), "components": chosen, "bytes": len(source.encode()),
                      "sha256": sha256(source.encode()).hexdigest()}))


if __name__ == "__main__":
    main()
