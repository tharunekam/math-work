"""Render independently checkable kernel proofs from binary resolution trees."""
import argparse
import hashlib
import json
from pathlib import Path


def build(row):
    number, word = row["case"], row["word"]
    name = f"case{number:03}"
    lines = []
    def node(tree, tag, path):
        if isinstance(tree, dict):
            parents = tree["parents"]
            assert len(parents) > 0 and all(type(p) is int and 0 <= p < 9552 + len(path) for p in parents)
            data = "[" + ",".join(map(str, parents)) + "]"
            lines.append(f"private def {name}_{tag} : Tree := .leaf {data}")
            method = f"by\n  unfold {name}_{tag} Tree.Valid\n  decide +kernel"
        else:
            pivot, yes, no = tree
            assert type(pivot) is int and pivot > 0
            yl = node(yes, tag + "Y", path + [(pivot, True)])
            nl = node(no, tag + "N", path + [(pivot, False)])
            lines.append(f"private def {name}_{tag} : Tree := .split {pivot} {yl} {nl}")
            method = f"⟨{yl}_valid, {nl}_valid⟩"
        p = "[" + ",".join(f"({k},{str(b).lower()})" for k,b in path) + "]"
        nm = f"{name}_{tag}"
        lines.append(f"private theorem {nm}_valid : {nm}.Valid {word} {p} := {method}")
        return nm
    root = node(row["tree"], "root", [])
    lines.extend([f"theorem excludes_{name} (v : Nat → Bool)",
        "    (base : ∀ i, i < 9538 → (baseAt i).Holds v)",
        f"    (bits : ∀ j, j < 14 → v (unitIndex j) = ({word} : Nat).testBit j) : False :=",
        f"  refute {word} {root} {root}_valid v base bits",
        f"#print axioms excludes_{name}"])
    return "\n".join(lines)

if __name__ == "__main__":
    ps=argparse.ArgumentParser()
    ps.add_argument("trees",type=Path)
    ps.add_argument("output",type=Path)
    ps.add_argument("indices",nargs="+",type=int)
    args=ps.parse_args()
    rows={o["case"]:o for o in map(json.loads,args.trees.read_text().splitlines())}
    assert len(args.indices)==len(set(args.indices)) and len(set(rows[i]["word"] for i in args.indices))==len(args.indices)
    prefix="import DirectTree\n\n/-! Direct contradictions from the selected Erdős 107 rows and fixed sign words. -/\nnamespace E107.DirectTree\nopen Fleet107 E107.PackedUnitCases\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n"
    args.output.write_text(prefix+"\n\n".join(build(rows[i]) for i in args.indices)+"\nend E107.DirectTree\n")
