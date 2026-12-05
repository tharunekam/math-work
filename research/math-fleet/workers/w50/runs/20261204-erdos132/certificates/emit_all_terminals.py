"""Generate small Lean modules and one theorem covering every retained terminal row."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("table", type=Path)
parser.add_argument("out", type=Path)
args = parser.parse_args()
args.out.mkdir(parents=True, exist_ok=True)
rows = [tuple(map(int, line.split())) for line in args.table.read_text().splitlines()]
if len(rows) != 750 or len({row[:4] for row in rows}) != 750:
    raise ValueError("expected exactly 750 distinct retained terminal configurations")
for parent, seven, eight, nine, witness in rows:
    if not (0 <= parent < 5525 and 0 <= seven < 4**6 and 0 <= eight < 4**7
            and 0 <= nine < 4**8 and 0 <= witness < 2**64 and witness % 65536 < 5525):
        raise ValueError("terminal row exceeds a Lean field bound")

def source(name, lines):
    (args.out / (name + ".lean")).write_text("\n".join(lines) + "\n")

names = []
for start in range(0, len(rows), 25):
    block = rows[start:start+25]
    name = f"TerminalRows{start:03d}"
    names.append(name)
    lines = ["module", "public import CoverageTerminalCore", "public section",
             f"namespace Erdos132.Coverage.Terminal.{name}", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 8192", ""]
    pages = []
    for index in range(0, len(block), 4):
        page = f"page{index // 4}"
        pages.append(page)
        values = ["⟨" + ", ".join(map(str, row)) + "⟩" for row in block[index:index+4]]
        lines.extend([f"@[expose] def {page} : List Row := [" + ", ".join(values) + "]",
                      f"theorem {page}_valid : {page}.all (fun r => decide (Valid r)) = true := by decide", ""])
    valid = ", ".join(page + "_valid" for page in pages)
    lines.extend(["@[expose] def pages : List (List Row) := [" + ", ".join(pages) + "]",
                  "theorem checked : pages.all (fun p => p.all (fun r => decide (Valid r))) = true := by",
                  f"  simp [pages, {valid}]",
                  f"end Erdos132.Coverage.Terminal.{name}",
                  f"#print axioms Erdos132.Coverage.Terminal.{name}.checked"])
    source(name, lines)

lines = ["module"] + ["public import " + name for name in names]
lines.extend(["public section", "namespace Erdos132.Coverage.Terminal.All",
              "set_option maxRecDepth 8192", "set_option maxHeartbeats 0", "",
              "@[expose] def groups : List (List (List Row)) := [" + ", ".join(n + ".pages" for n in names) + "]",
              "theorem count : (groups.map (fun g => (g.map List.length).sum)).sum = 750 := by decide",
              "theorem checked : groups.all (fun g => g.all (fun p => p.all (fun r => decide (Valid r)))) = true := by",
              "  simp [groups, " + ", ".join(n + ".checked" for n in names) + "]", "",
              "theorem all_witnesses {g : List (List Row)} (hg : g ∈ groups)",
              "    {p : List Row} (hp : p ∈ g) (r : Row) (hr : r ∈ p) : Valid r :=",
              "  sound p ((List.all_eq_true.mp ((List.all_eq_true.mp checked) g hg)) p hp) r hr",
              "end Erdos132.Coverage.Terminal.All",
              "#print axioms Erdos132.Coverage.Terminal.All.count",
              "#print axioms Erdos132.Coverage.Terminal.All.all_witnesses"])
source("AllTerminalRows", lines)
(args.out / "terminal-modules.txt").write_text("\n".join(names) + "\n")
