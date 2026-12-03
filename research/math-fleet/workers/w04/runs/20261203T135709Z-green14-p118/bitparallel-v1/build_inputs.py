"""Extract two p=118 residuals from the archived Lean state tree and fit the retained 7-choice planner."""
import csv
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
FLEET = HERE.parents[1] / "fleet-w04"
BASE = FLEET / "green14-check/archived-original-H4.lean"
REPLAY = FLEET / "independent-leaf-replay/replay.py"
TABLE = FLEET / "independent-leaf-replay/leaves.tsv"
PLANS = FLEET / "heuristic-diagnostic"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    source = BASE.read_text()
    assert digest(BASE) == "8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15"
    replay = runpy.run_path(str(REPLAY))
    replay["verify_encoding"](source)
    states = dict(replay["extract_leaves"](source, 118))
    table = {int(r["leaf"]): int(r["nodes"]) for r in csv.DictReader(TABLE.read_text().splitlines(), delimiter="\t") if r["first_red"] == "118"}
    assert set(states) == set(table) and sum(table.values()) == 41368311
    leaves = sorted(table, key=lambda x: (table[x], x))
    chosen = [leaves[len(leaves) // 2], leaves[-1]]
    assert chosen == [1152, 1343]
    transitions = {int(child): (op, int(parent), int(point)) for child, op, parent, point in re.findall(r"^private def t118_(\d+) : State := (choose|erase) t118_(\d+) (\d+)$", source, re.M)}
    records = []
    for leaf in chosen:
        red, possible = states[leaf]
        words = replay["words"](red) + replay["words"](possible)
        line = " ".join(map(str, [118, leaf, *words])) + "\n"
        fit = subprocess.run([str(PLANS / "plan-search")], input=line, capture_output=True, text=True, check=True, timeout=120)
        plan = json.loads(fit.stdout)
        assert plan["p"] == 118 and plan["leaf"] == leaf and plan["outcome"] == "closed"
        route = []
        child = leaf
        while child:
            op, parent, point = transitions[child]
            route.append({"state": child, "parent": parent, "op": op, "point": point})
            child = parent
        records.append({"leaf": leaf, "baseline_tree_nodes": table[leaf], "red": sorted(red), "possible": sorted(possible), "path_from_t118_0": list(reversed(route)), "planner": plan})
    paths = [BASE, REPLAY, TABLE, PLANS / "plan.cpp", PLANS / "search.cpp", PLANS / "plan-search"]
    result = {"scope": "Two specific residuals of p=118; this is a native diagnostic", "input_hashes": {str(p.relative_to(FLEET)): digest(p) for p in paths}, "root": {"p": 118, "red": [118, 217], "blue": list(range(108, 118))}, "records": records}
    (HERE / "states.json").write_text(json.dumps(result, indent=2) + "\n")
    print([(r["leaf"], r["planner"]["plan_by_split_index"], r["planner"]["nodes"]) for r in records])


if __name__ == "__main__":
    main()
