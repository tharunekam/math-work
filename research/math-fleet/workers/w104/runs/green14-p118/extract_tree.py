import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here / "upstream"))
from packed import N, propagate
from adaptive import branch_point

item = json.loads((here / "upstream" / "state-1146.json").read_text())
pins = [(118, True), (217, True)] + [(p, False) for p in range(108, 118)]
pins.extend((p, op == "choose") for _, _, op, p in item["path"])
red = sum(1 << p for p, colour in pins if colour)
blue = sum(1 << p for p, colour in pins if not colour)
plan = item["planner"]["plan_by_split_index"]
nodes = []
def explore(red, blue, index):
    live, r, b, rounds = propagate(1, red, blue)
    if not live:
        nodes.append({"fuel": rounds})
    else:
        p = branch_point(r, b, index, plan)
        t = explore(r | (1 << p), b, 2 * index + 1)
        f = explore(r, b | (1 << p), 2 * index + 2)
        nodes.append({"fuel": rounds, "point": p, "true": t, "false": f})
    return len(nodes) - 1
root = explore(red, blue, 0)
print(f"nodes={len(nodes)} splits={sum('point' in x for x in nodes)} sum_rounds={sum(x['fuel'] for x in nodes)}")
result = {"pins": pins, "nodes_postorder": nodes, "root": root, "red": red, "blue": blue}
(here / "residual-1146-tree.json").write_text(json.dumps(result, separators=(",", ":")) + "\n")
