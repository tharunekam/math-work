from pathlib import Path
import hashlib
import json
import re
import sys

def make_class(target, label, table):
    text = table.read_text(encoding="utf-8")
    groups = re.findall(r"^def (rows[0-9]+) : List Nat", text, re.M)
    if not groups or len(groups) != len(set(groups)):
        raise ValueError(f"invalid group declarations in {table}")
    numerical = f"Erdos132.AnchoredDeck.TenAnchor{label}"
    scope = f"Erdos132.AnchorFields.Codec{label}"
    modules = []
    for index, group in enumerate(groups):
        name = f"Codec{label}Rows{index:02d}"
        module = f"""import AnchorCodecAppend
import TenAnchor{label}Tables

namespace {scope}
open {numerical}

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem old{index:02d} : {group}.all oldTest = true := by decide +kernel
theorem join{index:02d} : groupedTest old {group} = true := by decide +kernel

end {scope}
#print axioms {scope}.old{index:02d}
#print axioms {scope}.join{index:02d}
"""
        (target / (name + ".lean")).write_text(module, encoding="utf-8")
        modules.append(name)
    name = f"Codec{label}All"
    old = ",".join(f"old{i:02d}" for i in range(len(groups)))
    same = ",".join(f"join{i:02d}" for i in range(len(groups)))
    imports = "\n".join("import " + m for m in modules)
    joined = " ++ ".join(groups)
    module = f"""{imports}
import TenAnchor{label}All

namespace {scope}
open {numerical}
open Erdos132.AnchoredDeck

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem splitOld : old = {joined} := by rfl

theorem recode (w : Nat) (hw : w ∈ old) : CanonicalOld w := by
  apply canonical_of_test (old:=old) _ hw
  rw [splitOld]
  simp only [List.all_append,{old},Bool.true_and]

theorem join_rows : groupedTest old old = true := by
  apply (congrArg (fun rs => groupedTest old rs = true) splitOld).mpr
  simp only [grouped_append,{same},Bool.true_and]

theorem reconstruct_card (g : Fields) (order : g.key 4 < g.key 5) (color : g.hue 4 5 < 5)
    (faces : ∀ i, i<6 → ∃ w ∈ old, Agrees 5 (readCard w) (deleted g i)) :
    ∃ w ∈ fresh, Agrees 6 (readCard w) g :=
  six_from_five old fresh g order color recode
    (fun _ ha _ hb shared ordered h hh => joins_of_test join_rows ha hb shared ordered h hh)
    (fun _ ha _ hb hp ho _ hh hf => {numerical}.universal ha hb hp ho hh hf) faces

end {scope}
#print axioms {scope}.recode
#print axioms {scope}.join_rows
#print axioms {scope}.reconstruct_card
"""
    (target / (name + ".lean")).write_text(module, encoding="utf-8")
    return modules + [name]

def main():
    target = Path(sys.argv[1])
    target.mkdir(parents=True, exist_ok=True)
    base = Path(__file__).resolve().parent.parent
    modules = []
    for label in "AB":
        modules.extend(make_class(target, label, base / f"TenAnchor{label}Tables.lean"))
    manifest = {m: hashlib.sha256((target / (m + ".lean")).read_bytes()).hexdigest() for m in modules}
    (target / "codec-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

if __name__ == "__main__":
    main()
