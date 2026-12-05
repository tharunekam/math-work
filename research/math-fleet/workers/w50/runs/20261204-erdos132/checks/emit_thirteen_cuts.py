"""Emit ordinary Lean kernel checks for all 1,129 certified ten-site cuts."""
import argparse
import csv
from pathlib import Path


def write_modules(table, dest):
    with table.open() as handle:
        certs = list(csv.DictReader(handle, delimiter="\t"))
    if len(certs) != 1129 or len({r["word_base8_le"] for r in certs}) != 1129:
        raise ValueError("expected 1,129 distinct labelled distance words")
    dest.mkdir(exist_ok=True, parents=True)
    modules = []
    block_size = 24
    for lo in range(0, len(certs), block_size):
        limit = min(lo + block_size, len(certs))
        module = f"ThirteenCutBlock{lo // block_size:02d}"
        modules.append(module)
        rows = [f"⟨{r['word_base8_le']},{r['deleted_vertex_mask']},{r['missing_core_colour']}⟩"
                for r in certs[lo:limit]]
        text = ["import ThirteenCutCore", "", "namespace Erdos132.ThirteenCuts",
                "namespace " + module, "set_option maxHeartbeats 8000000",
                "set_option maxRecDepth 18000", "",
                "def entries : List Cut := [" + ",\n  ".join(rows) + "]", "",
                "theorem valid : entries.all checked = true := by decide",
                "end " + module, "end Erdos132.ThirteenCuts",
                "#print axioms Erdos132.ThirteenCuts." + module + ".valid", ""]
        (dest / (module + ".lean")).write_text("\n".join(text))
    combined = ["import " + module for module in modules]
    combined.extend(["", "namespace Erdos132.ThirteenCuts", "set_option maxRecDepth 18000",
                     "def allInputs : List (List Cut) := [" +
                     ",".join(m + ".entries" for m in modules) + "]", "",
                     "theorem table_size : (allInputs.map List.length).sum=1129 := by decide",
                     "theorem verified {q : Cut} (member : ∃ block ∈ allInputs, q∈block) : Good q := by",
                     "  obtain ⟨block,hb,hq⟩ := member",
                     "  change block ∈ [" + ",".join(m + ".entries" for m in modules) + "] at hb",
                     "  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb",
                     "  rcases hb with " + "|".join(["rfl"] * len(modules))])
    for m in modules:
        combined.append("  · exact of_member " + m + ".valid hq")
    combined.extend(["end Erdos132.ThirteenCuts", "#print axioms Erdos132.ThirteenCuts.verified", ""])
    (dest / "ThirteenAllCuts.lean").write_text("\n".join(combined))
    (dest / "blocks.txt").write_text("\n".join(modules) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    write_modules(args.table, args.dest)
