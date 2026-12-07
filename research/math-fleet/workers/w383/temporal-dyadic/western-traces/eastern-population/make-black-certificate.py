"""Generate the Lean lookup DAG and eight kernel certificates from the rank JSON."""
import json
import sys
from pathlib import Path

table = json.loads(Path(sys.argv[1]).read_text())
out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
leaf = table["leaf"]
nodes = table["nodes"]
root = table["root"]
if (leaf, root, len(nodes)) == (218, 6599, 6382):
    cost, price, depth, namespace, prefix = 31, 185, 27, "Rule30EasternRank", "EasternRank"
elif (leaf, root, len(nodes)) == (73, 10815, 10743):
    cost, price, depth, namespace, prefix = 9, 53, 35, "Rule30EasternRank53", "EasternRank53"
else:
    raise ValueError("unexpected rank certificate")
cap = leaf - 1

def rank_name(i):
    return f"(Rank.leaf {i})" if i < leaf else f"r{i}"

def output(name, lines):
    (out / (name + ".lean")).write_text("\n".join(lines) + "\n")

prior = "DecisionPotentials"
for start in range(0, len(nodes), 350):
    name = prefix + "Data" + f"{start // 350:02d}"
    lines = ["prelude", f"import {prior}", "", f"namespace {namespace}",
             "open Rule30DecisionPotential (Rank)"]
    for j in range(start, min(start + 350, len(nodes))):
        a, b = nodes[j]
        if not (0 <= a < j + leaf and 0 <= b < j + leaf):
            raise ValueError(f"malformed rank node {j}")
        lines.append(f"def r{j + leaf} : Rank := .branch {rank_name(a)} {rank_name(b)}")
    lines.append(f"end {namespace}")
    output(name, lines)
    prior = name

parts = []
for idx in range(8):
    b, c, d = ["true" if (idx >> shift) & 1 else "false" for shift in (2, 1, 0)]
    part = f"{prefix}Case{idx}"
    lines = ["prelude", f"import {prior}", f"namespace {namespace}",
             "open Rule30DecisionPotential (check)", "open Rule30SharpFlipTransfer (tick bit)",
             "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
             f"theorem case{idx} : check {depth} ((r{root}.take {c}).take {d})",
             f"    (r{root}.take (tick {b} {c} {d})) {c} {d} ({cost}*bit {d}) ({price}*bit {b}) = true := by",
             "  decide +kernel", f"end {namespace}",
             f"#print axioms {namespace}.case{idx}"]
    output(part, lines)
    parts.append(part)
lines = ["prelude"] + [f"import {p}" for p in parts] + [
    f"namespace {namespace}", "open Rule30DecisionPotential (population)",
    "open Rule30SharpFlipTransfer (Orbit Law bit)", "open Rule30WindowSum (total)",
    "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
    f"private theorem cap : r{root}.maxValue ≤ {cap} := by decide +kernel",
    "theorem black_population (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :",
    f"    {cost}*total (fun i=>bit (x (a+i) (z+2))) n ≤",
    f"      {price}*total (fun i=>bit (x (a+i) z)) n+{cap} := by",
    f"  apply population r{root} {cost} {price} {depth} {cap} cap _ x law a n z",
    "  intro b c d", "  cases b <;> cases c <;> cases d"]
lines += [f"  · exact case{idx}" for idx in range(8)]
lines += [f"end {namespace}", f"#print axioms {namespace}.black_population"]
output("EasternBlackPopulation" if cost == 31 else "EasternBlackPopulation53", lines)
