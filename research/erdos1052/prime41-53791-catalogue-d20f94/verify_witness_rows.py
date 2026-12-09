"""Check every literal successor witness against the independently factored catalogue."""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
certificate = json.loads((HERE / "realization.json").read_text())
modules = sorted(HERE.glob("Catalogue53791SuccessorRows[0-9][0-9].lean"))
if len(modules) != 19:
    raise SystemExit("Expected 19 successor row modules")
source = "\n".join(p.read_text() for p in modules)
pattern = re.compile(r"⟨(\d+), (\d+), (\d+), (\[[\d, ]*\])⟩")
witnesses = []
for line in source.splitlines():
    stripped = line.strip()
    if not stripped.startswith("⟨"):
        continue
    p, a, b, children = pattern.fullmatch(stripped.removesuffix(",").removesuffix("]")).groups()
    witnesses.append([int(p), int(a), int(b), json.loads(children)])
expected = [record[:4] for record in certificate["rows"]]
if len(witnesses) != 295 or witnesses != expected:
    raise SystemExit("Literal successor rows differ from the independently factored catalogue")
print(f"{len(witnesses)} ordered row witnesses match realization.json exactly")
