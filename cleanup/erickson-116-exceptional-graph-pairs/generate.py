"""Produce the 116 finite Erickson exclusion proofs from the published graph witnesses."""
from hashlib import sha256
from pathlib import Path
import json
import sys


def generate(witnesses, directory):
    raw = witnesses.read_bytes()
    if sha256(raw).hexdigest() != "633f0b4ae65c36bd058d97ed2af0345e7dac53d868333fb5d8e0507cd6e8c8f2":
        raise ValueError("expected the original balanced-support witness packet")
    rows = json.loads(raw)["graphs"]
    if len(rows) != 116 or len({(c, m) for m, c, *_ in rows}) != 116:
        raise ValueError("expected 116 distinct pairs")
    directory.mkdir(parents=True, exist_ok=True)
    groups = [[] for _ in range(16)]
    loads = [0] * len(groups)
    weight = lambda row: (row[2]+1) * (row[3]+1) * (row[4]+1)
    for row in sorted(rows, key=lambda row: (-weight(row), row)):
        group = min(range(len(groups)), key=loads.__getitem__)
        groups[group].append(row)
        loads[group] += weight(row)
    common = "namespace EricksonExceptionalGraphs\nopen EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs\n"
    modules = []
    decls = {}
    for i, group in enumerate(groups):
        name = f"ExceptionalGraphs{i:02}"
        modules.append(name)
        lines = ["import HomogeneousAvoid\n", common, "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\n"]
        for m, c, a, b, d, code in sorted(group):
            modes = ",".join(str(code // 3**i % 3) for i in range(9))
            decl = f"avoid_{c}_{m}"
            decls[c,m] = decl
            lines.extend([f"theorem {decl} : ¬ P {c} {m} := by",
                          "  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w " + str(c) + " " + str(m) + " :=",
                          f"    checked (w := ⟨{a},{b},{d},⟨{modes}⟩⟩) (c := {c})",
                          f"      (mask := 2 ^ {m}) (by decide +kernel) {m} (by decide +kernel)",
                          "  exact homogeneous_avoids hw\n"])
        (directory / (name + ".lean")).write_text("\n".join([*lines, "end EricksonExceptionalGraphs", ""]))
    links = [f"  ⟨{c}, {m}, {d}⟩" for (c,m), d in sorted(decls.items())]
    lines = [*(f"import {n}" for n in modules), "", common, "structure Exclusion where", "  total : Nat",
             "  target : Nat", "  excludes : ¬ P total target", "", "def graphRows : List Exclusion := [",
             ",\n".join(links) + "]", "", "def graphPairs : List (Nat × Nat) :=",
             "  graphRows.map (fun r => (r.total, r.target))", "",
             "theorem graph_exclusions {c m : Nat} (h : (c,m) ∈ graphPairs) : ¬ P c m := by",
             "  change (c,m) ∈ graphRows.map (fun r => (r.total, r.target)) at h",
             "  obtain ⟨r, _, e⟩ := List.mem_map.mp h", "  have hc : r.total = c := congrArg Prod.fst e",
             "  have hm : r.target = m := congrArg Prod.snd e", "  simpa only [← hc, ← hm] using r.excludes",
             "", "end EricksonExceptionalGraphs", ""]
    (directory / "ExceptionalGraphPairs.lean").write_text("\n".join(lines))
    audit = ["import ExceptionalGraphPairs", "", "open OMA.S_opg_exact_colorings_of_graphs", ""]
    for (c,m), decl in sorted(decls.items()):
        name = "EricksonExceptionalGraphs." + decl
        audit += [f"example : ¬ P {c} {m} := {name}", f"#print axioms {name}"]
    audit += ["#check EricksonExceptionalGraphs.graph_exclusions",
              "#print axioms EricksonExceptionalGraphs.graph_exclusions", ""]
    (directory / "Audit.lean").write_text("\n".join(audit))
    files = {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(directory.glob("*.lean"))}
    result = {"pairs": len(rows), "prefixes": sum(loads), "modules": [*modules, "ExceptionalGraphPairs"],
              "loads": loads, "files": files}
    return result


if __name__ == "__main__":
    print(json.dumps(generate(Path(sys.argv[1]), Path(sys.argv[2])), indent=2, sort_keys=True))
