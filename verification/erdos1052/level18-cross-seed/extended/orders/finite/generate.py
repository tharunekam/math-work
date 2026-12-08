"""Render the complete eight-row Lean certificate modules from the original ordered seed table."""
import argparse
import json
from pathlib import Path
import re

BLOCK_SIZE = 8


def generate(table, lean_table, output):
    records = json.loads(table.read_text())
    if (records["level"], records["base"]) != (18, 53):
        raise ValueError("Unexpected level or base")
    pairs = [(row["d"], row["paths"][0][0]) for row in records["rows"]]
    literal = lean_table.read_text().split("def seeds : List (Nat × Nat) := [", 1)[1].split("]", 1)[0]
    original = [(int(d), int(q)) for d, q in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", literal)]
    if pairs != original or len(set(pairs)) != 263 or len(pairs) != 263:
        raise ValueError("The arithmetic data and original 263 pairs disagree")
    output.mkdir(exist_ok=True, parents=True)
    names, groups, facts = [], [], []
    for start in range(0, len(pairs), BLOCK_SIZE):
        index = start // BLOCK_SIZE
        name, group, fact = f"IndependentOrderBlock{index:02d}", f"group{index:02d}", f"checked{index:02d}"
        names.append(name)
        groups.append(group)
        facts.append(fact)
        data = ", ".join(f"({d},{q})" for d, q in pairs[start:start + BLOCK_SIZE])
        (output / (name + ".lean")).write_text(f"""prelude
import IndependentOrderCheck

namespace L18IndependentOrders

def {group} : List (Nat × Nat) := [{data}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem {fact} : {group}.all check = true := by decide +kernel
end L18IndependentOrders
""")
    imports = "".join("import " + n + "\n" for n in names)
    application = facts[0]
    for i in range(1, len(facts)):
        application = f"@combine ({' ++ '.join(groups[:i])}) {groups[i]} ({application}) {facts[i]}"
    aggregate = ("prelude\n" + imports + "\nnamespace L18IndependentOrders\n\n"
                 + "def rows := " + " ++ ".join(groups) + "\n")
    aggregate += "attribute [local irreducible] " + " ".join(groups) + "\n\n"
    aggregate += """private theorem combine {xs ys : List (Nat × Nat)} (hx : xs.all check = true)
    (hy : ys.all check = true) : (xs ++ ys).all check = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

set_option maxRecDepth 16000 in
theorem all_checked : rows.all check = true :=
  """ + application + "\n\nend L18IndependentOrders\n"
    (output / "IndependentOrderAggregate.lean").write_text(aggregate)
    return names


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("lean_table", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.table, args.lean_table, args.output)
