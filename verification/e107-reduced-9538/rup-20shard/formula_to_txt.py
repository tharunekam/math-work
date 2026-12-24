"""Convert formula.json into the word-sorted text format expected by decode_all990."""
import json
import sys
from pathlib import Path

fj = json.loads(Path(sys.argv[1]).read_text())
cases = sorted(fj["cases"], key=lambda c: c["word"])
lines = [f"{len(fj['raw'])} {len(cases)}"]
for r in fj["raw"]:
    lines.append(f"{len(r)} " + " ".join(map(str, r)))
for c in cases:
    lines.append(f"{c['index']} {c['word']} " + " ".join(map(str, c["units"])))
Path(sys.argv[2]).write_text("\n".join(lines) + "\n")
