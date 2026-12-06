"""Check exact parent, sibling, depth and terminal coverage of five finite P1 search receipts."""
import argparse
from collections import Counter
from pathlib import Path
import json


def read(f):
    return json.loads(Path(f).read_text())


def main():
    p = argparse.ArgumentParser()
    p.add_argument("roots")
    p.add_argument("trees", nargs="+")
    args = p.parse_args()
    roots = read(args.roots)["rows"]
    assert len(roots) == 281 and len({tuple(r["id"]) for r in roots}) == 281
    pos = {tuple(r["id"]): r["node"] for r in roots if r["node"].get("options")}
    assert len(pos) == 272
    base = Counter(r["node"]["end"][0] if "end" in r["node"] else
                   ("open" if r["node"]["options"] else "empty") for r in roots)
    assert dict(base) == {"ambient-overflow": 3, "open": 272, "empty": 6}
    seen = set()
    kinds = Counter()
    hist = Counter()
    for f in args.trees:
        for r in read(f)["rows"]:
            key = tuple(r["id"])
            assert key in pos and key not in seen and len(r["pending"]) == 0
            seen.add(key)
            nodes = r["nodes"]
            assert nodes[0] == pos[key]
            queue = [()]
            for n in nodes:
                path = tuple(tuple(v) for v in n["path"])
                assert path == queue.pop()
                hist[len(path)] += 1
                if "options" in n:
                    options = n["options"]
                    assert options == sorted(set(options)) and "end" not in n
                    assert 0 < n["axis"] < 2187
                    assert all(0 <= t < 2187 for t in options)
                    queue.extend(path + ((n["axis"], t),) for t in reversed(options))
                    kinds["branch" if options else "empty"] += 1
                else:
                    end = n["end"]
                    k = end[0] if isinstance(end, list) else end
                    assert k not in {"complete-internal-pair-table", "proper-closed-noncollinear"}
                    assert k in {"outside", "capacity", "ambient-overflow",
                                 "translated-fragment", "distinct-translates"}
                    kinds[k] += 1
            assert not queue
    assert seen == set(pos) and sum(kinds.values()) == 4001
    print(json.dumps({"conditioned_roots": len(roots), "root_counts": base,
                      "covered_open_roots": len(seen), "tree_nodes": sum(kinds.values()),
                      "nodes_by_depth": hist, "nodes_by_outcome": kinds,
                      "pending": 0, "internal_tables": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
