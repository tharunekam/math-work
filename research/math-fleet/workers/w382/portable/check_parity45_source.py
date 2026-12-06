"""Check that every program in the self-contained submission is the independently replayed one."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
programs = json.loads((root / "parity45-programs.json").read_bytes())
source = (root / "proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R1.H3.R1.H1.lean").read_text()
for name, rows in zip(("even13", "odd13", "even14"), programs, strict=True):
    blocks = re.findall(r"private def " + name + r"Part\d+ : List Profile := \[\n(.*?)\]\n\n", source, re.S)
    actual = []
    for block in blocks:
        for word, bank in re.findall(r"⟨(\d+), #\[([^\]]*)\]⟩", block):
            actual.append((int(word), [int(n.strip(), 16) for n in bank.split(",")]))
    expected = [(r["fixed"], [int(n, 16) for n in r["instructions"]]) for r in rows]
    if actual != expected:
        raise ValueError(f"physical certificate mismatch in {name}")
    print(f"{name}: {len(actual)} physical programs agree")
