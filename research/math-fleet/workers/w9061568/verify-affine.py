"""Check the arithmetic lemmas and print a reproducible receipt as JSON."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
source = here / "AffineRatioBounds.lean"
data = source.read_bytes()
names = re.findall(r"^theorem\s+(\w+)", data.decode(), re.MULTILINE)
results = []
with tempfile.TemporaryDirectory() as tmp:
    audit = Path(tmp) / "Audit.lean"
    audit.write_text("prelude\nimport AffineRatioBounds\n" + "".join(
        f"#print axioms FourPointLines.{name}\n" for name in names))
    env = dict(os.environ, LEAN_PATH=tmp)
    for command, cwd in [
        ([lean, "--version"], here),
        ([lean, "-j1", "-DwarningAsError=true", "-o", str(Path(tmp) / "AffineRatioBounds.olean"), source.name], here),
        ([lean, "-j1", "-DwarningAsError=true", audit.name], tmp),
    ]:
        check = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
        results.append(dict(command=[v.replace(tmp, "$BUILD") for v in command], stdout=check.stdout,
                            stderr=check.stderr, exit_status=check.returncode))
        if check.returncode:
            print(json.dumps(results, indent=2))
            sys.exit(check.returncode)
    axioms = set(re.findall(r"(?:depends on axioms|depends on the axioms): \[([^\]]*)\]", results[-1]["stdout"]))
    found = {a.strip() for line in axioms for a in line.split(",") if a.strip()}
    if len(results[-1]["stdout"].splitlines()) != len(names) or found - {"propext", "Quot.sound", "Classical.choice"} or "sorryAx" in results[-1]["stdout"]:
        raise RuntimeError(results[-1]["stdout"])
print(json.dumps(dict(scope="Arithmetic helper lemmas; the unrestricted registered proposition remains open.",
                      worker_base_commit="14b3a71a5a991a4fb30d23ec110abc61cc853750",
                      source=source.name, sha256=hashlib.sha256(data).hexdigest(),
                      git_blob=subprocess.check_output(["git", "hash-object", str(source)], text=True).strip(),
                      theorems=names, checks=results), indent=2))
