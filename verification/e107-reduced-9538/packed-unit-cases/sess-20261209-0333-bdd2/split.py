"""Split the original 101-row finite certificate into independent Lean modules."""
import hashlib
from pathlib import Path
import re

expected = {
    "CoreTraceAndFleet.lean": "35f3e322237dcb76d4ce07199d38645674a971f3fa68b2d98474f75741231e54",
    "PackedUnitCases.lean": "8d504d07b8c5a9100f43728c71bc1760c2bf1f1a322ef910a419af182cc4fe62",
}
for name, digest in expected.items():
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise ValueError(f"Unexpected source bytes for {name}")

source = Path("PackedUnitCases.lean").read_text()
boundary = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\ntheorem all_checked"
definitions, _ = source.split(boundary, 1)
Path("PackedDefinitions.lean").write_text(definitions + "end E107.PackedUnitCases\n")
rows = re.findall(r"^  (⟨\d+, \d+, \[[\d,]+\]⟩)", definitions, re.MULTILINE)
if len(rows) != 101:
    raise ValueError(f"Expected 101 original samples, found {len(rows)}")

prefix = "import PackedDefinitions\nnamespace E107.PackedUnitCases\nopen Fleet107\n"
for index, row in enumerate(rows):
    name = f"{index:03}"
    declaration = f"def witness{name} : Sample := {row}\n"
    claim = f"theorem checked{name} : result witness{name}.word witness{name}.parents = empty := by decide +kernel\n"
    options = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n"
    audit = f"#print axioms checked{name}\nend E107.PackedUnitCases\n"
    Path(f"PackedWitness{name}.lean").write_text(prefix + declaration + options + claim + audit)
