"""Rebuild the single-file input used by the comparison Lean web checker."""
import json
from pathlib import Path

worker = Path(__file__).resolve().parent
receipt = json.loads((worker / "COMPARISON-CHECK.json").read_text())
source = "".join("import " + name + "\n" for name in receipt["stock_imports"]) + "\n"
for module in receipt["ordered_modules"]:
    original = (worker / module["path"]).read_text()
    import_free = "\n".join(line for line in original.split("\n")
                            if line != "prelude" and not line.startswith("import "))
    source += "-- Source module " + module["name"] + "\n" + import_free + "\n"
source += "\n" + "".join("#print axioms " + decl + "\n"
                          for decl in receipt["appended_axiom_queries"])
import hashlib
assert hashlib.sha256(source.encode()).hexdigest() == receipt["combined_sha256"]
print(source, end="")
