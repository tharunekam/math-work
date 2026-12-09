"""Check every literal successor witness against the independently factored catalogue."""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
certificate = json.loads((HERE / "realization.json").read_text())
source = (HERE / "Catalogue53791Witness.lean").read_text()
prefix = "def rows : List SuccessorRow := [\n"
suffix = "]\n\nprivate def valid"
body = source.split(prefix, 1)[1].split(suffix, 1)[0]
pattern = re.compile(r"⟨(\d+), (\d+), (\d+), (\[[\d, ]*\])⟩")
witnesses = []
for line in body.splitlines():
    p, a, b, children = pattern.fullmatch(line.strip().removesuffix(",")).groups()
    witnesses.append([int(p), int(a), int(b), json.loads(children)])
expected = [record[:4] for record in certificate["rows"]]
if len(witnesses) != 295 or witnesses != expected:
    raise SystemExit("Literal successor rows differ from the independently factored catalogue")
print(f"{len(witnesses)} ordered row witnesses match realization.json exactly")
