"""Measure the actual F6 source commands whose names are in the checked native proof graph."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def measure(candidate, native_graph, source_map, packaging):
    sys.path.insert(0, str(packaging.resolve()))
    import flatten
    import source_graph

    data = candidate.read_bytes()
    source_sha = digest(data)
    if source_sha != "9ee34099ebb106cd0a57dacb98c20aa7f541d0b861a6e510205d587da4aa385e":
        raise ValueError("Unexpected candidate source")
    native = gzip.decompress(native_graph.read_bytes())
    native_sha = digest(native)
    if native_sha != "5b5f3e5e53f0bd55bedb33c5e6c5aaf7080a16990309da8f88071a39ef082e0a":
        raise ValueError("Unexpected native reachable-declaration graph")
    spans = json.loads(source_map.read_text(encoding="utf-8"))
    if spans["sha256"] != source_sha:
        raise ValueError("Source map does not describe this proof")
    lines = data.decode("utf-8").splitlines(keepends=True)
    rows = [json.loads(line) for line in native.splitlines()]
    names = {row["name"] for row in rows}
    stems = {(row["module"], row["name"].rsplit(".", 1)[-1]) for row in rows}
    if len(names) != 4593:
        raise ValueError("Incomplete native graph")
    modes = {mode: {"lines": set(), "names": [], "modules": set()}
             for mode in ("qualified_exact", "qualified_or_local_stem")}
    total = 0
    for unit, first, last in spans["modules"]:
        unit_text = "".join(lines[first - 1:last])
        _, nodes = source_graph.command_nodes(unit, unit_text)
        total += len(nodes)
        for node in nodes:
            exact = node.name in names
            by_stem = exact or (unit, node.short) in stems
            for mode, hit in (("qualified_exact", exact), ("qualified_or_local_stem", by_stem)):
                if hit:
                    selection = modes[mode]
                    selection["names"].append(node.name)
                    selection["modules"].add(unit)
                    selection["lines"].update(range(first - 1 + node.start, first - 1 + node.end))
    result = {"source_sha256": source_sha, "source_bytes": len(data), "native_graph_sha256": native_sha,
              "native_rows": len(rows), "candidate_lean_declarations": total, "source_modules": len(spans["modules"]),
              "modes": {}}
    for mode, selection in modes.items():
        indices = sorted(selection["lines"])
        selected = "".join(lines[i] for i in indices)
        without_comments = flatten.strip_comments(selected)
        joined = "".join(without_comments.split())
        result["modes"][mode] = {"matching_declarations": len(selection["names"]),
                                 "source_modules": len(selection["modules"]), "distinct_source_lines": len(indices),
                                 "represented_source_bytes": len(selected.encode()),
                                 "comment_free_bytes": len(without_comments.encode()),
                                 "non_whitespace_bytes": len(joined.encode()), "non_whitespace_codepoints": len(joined),
                                 "source_selection_sha256": digest(selected.encode()),
                                 "selection_without_comments_or_whitespace_sha256": digest(joined.encode())}
    return result


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, default=here / "candidate/kernel-protected/arxiv-2609.07551.lean")
    parser.add_argument("--graph", type=Path, default=here / "native-exact-reachable.jsonl.gz")
    parser.add_argument("--source-map", type=Path, default=here / "kernel-protected-source-ranges.json")
    parser.add_argument("--packaging", type=Path, default=here.parent / "midpoint-packaging")
    args = parser.parse_args()
    print(json.dumps(measure(args.candidate, args.graph, args.source_map, args.packaging), indent=2))


if __name__ == "__main__":
    main()
