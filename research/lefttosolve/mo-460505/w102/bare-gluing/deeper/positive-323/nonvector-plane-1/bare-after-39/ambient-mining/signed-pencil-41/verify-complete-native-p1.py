"""Compare the complete D41=1170 native-carrier roster and every explicit DFS edge."""
import argparse
import collections
import hashlib
import json
from pathlib import Path

def read(path):
    return json.loads(Path(path).read_text())

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("native_roster")
    ap.add_argument("forest")
    ap.add_argument("global_clauses", nargs="+")
    opt = ap.parse_args()
    doc = read(opt.forest)
    roots = read(opt.native_roster)["remaining"]
    clauses = {tuple(c["cells"]): c for file in opt.global_clauses for c in read(file)["rows"]}
    assert doc["specimen"] == 323 and doc["assumption"] == [41,1170] and doc["native_support"] == 29
    rows = doc["rows"]
    assert sorted((r["t"],r["id"]) for r in rows) == sorted(tuple(x) for x in roots)
    assert len(rows) == len({r["id"] for r in rows}) == 64
    assert len({r["t"] for r in rows}) == 29
    tallies = collections.Counter()
    called = set()
    for row in rows:
        active = [()]
        assert not row["pending"]
        for node in row["nodes"]:
            path = tuple(tuple(pair) for pair in node["path"])
            assert active and active.pop() == path
            if "options" in node:
                children = node["options"]
                assert "end" not in node and children == sorted(set(children))
                assert 0 < node["axis"] < 2187 and all(0 <= v < 2187 for v in children)
                active.extend(path + ((node["axis"], t),) for t in reversed(children))
                tallies["branch" if children else "empty"] += 1
            else:
                end = node["end"]
                name = end[0] if isinstance(end, list) else end
                assert name in {"translated-fragment","distinct-translates","ambient-overflow","outside",
                                "capacity","exhibited-signed-conflict","incompatible","closed-nine-short-hole",
                                "incompatible-fragment-lines","verified-ambient-clause"}, name
                if name == "verified-ambient-clause":
                    c = tuple(end[1])
                    assert c in clauses
                    assert len(clauses[c]["witness"]["joins"]) == 25
                    called.add(c)
                tallies[name] += 1
        assert active == []
    assert dict(tallies) == doc["terminal_histogram"] and sum(tallies.values()) == doc["nodes"] == 3665
    print(json.dumps({"roots":len(rows), "totals":29,"nodes":sum(tallies.values()),
                      "internal_tables":0,"open":0,"clause_dependencies":sorted(called),
                      "forest_sha256":hashlib.sha256(Path(opt.forest).read_bytes()).hexdigest()},
                     sort_keys=True))

if __name__ == "__main__":
    main()
