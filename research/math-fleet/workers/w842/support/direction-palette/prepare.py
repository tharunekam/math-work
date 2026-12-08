"""Bind the verified canonical graph modules and the local bridge to their exact bytes."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

formal = Path("formal")
src = Path("evidence", os.environ["PACKAGE"])
files = {
    "statements/opg-exact-colorings-of-graphs.lean": "9eaebb11215b51e094fb28ad5d06538766b06780",
    "reductions/opg-exact-colorings-of-graphs.R2.lean": "1bf66b78285f78b885bfdd463d060cb6af5470ea",
    "reductions/opg-exact-colorings-of-graphs.R2.H1.R1.lean": "32cb1c706f3a56bff32507b37aed4762defc0199",
}
for name, expected in files.items():
    data = Path("canonical", name).read_bytes()
    blob = hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
    assert blob == expected
    statement = name.startswith("statements/")
    lib = "OMAStatements" if statement else "OMAReductions"
    module = ("S_" if statement else "R_") + re.sub(r"[^a-zA-Z0-9]", "_", Path(name).stem)
    (formal/lib).mkdir(exist_ok=True)
    (formal/lib/(module+".lean")).write_bytes(data)
with (formal/"lakefile.toml").open("a") as out:
    for name in ("OMAStatements", "OMAReductions"):
        out.write(f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
for name in ("DirectionPalette.lean","Audit.lean"):
    (formal/name).write_bytes((src/name).read_bytes())
proof = (formal/"DirectionPalette.lean").read_bytes()
record = dict(worker_commit=os.environ["GITHUB_SHA"], formal=os.environ["FORMAL"],
              canonical=os.environ["CANONICAL"], mathlib=os.environ["MATHLIB"],
              ancestors=files, source_sha256=hashlib.sha256(proof).hexdigest())
Path("result/input.json").write_text(json.dumps(record,indent=2)+"\n")
