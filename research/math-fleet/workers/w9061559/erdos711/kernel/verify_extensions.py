"""Run the pinned stock Lean kernel on coprime modulus and row-monotonicity lemmas."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
lean = str(Path(sys.argv[1]).resolve())
receipt = Path(sys.argv[2])
modules = [
    ("WindowResidues", ["Init"]),
    ("CoprimeResidues", ["WindowResidues"]),
    ("HallCertificate", ["Init"]),
    ("ProgressionCertificate", ["HallCertificate"]),
    ("finite-cases/Hall96", ["ProgressionCertificate"]),
    ("finite-cases/MoreRows", ["Hall96"]),
]
declarations = [
    "WindowResidues.coprime_period_hits", "WindowResidues.coprime_row_realizes",
    "WindowResidues.coprime_row_all_windows_iff_cover", "WindowResidues.large_prime_row_iff_cover",
    "WindowCertificate.Case96.no_tuple", "WindowCertificate.Case96.minimum_length_bound",
    "WindowCertificate.hasTuple_first_rows", "WindowCertificate.bound_285_for_more_rows",
    "WindowCertificate.bound_285_at_100",
]
def sha(data):
    return hashlib.sha256(data).hexdigest()

version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
sources = {}
bodies = ["import Init\n"]
for module, dependencies in modules:
    key = module + ".lean"
    raw = (root / key).read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe)\b", raw)
    sources[key] = sha(raw)
    lines = raw.decode().splitlines(keepends=True)
    assert [line.strip()[7:] for line in lines if line.startswith("import ")] == dependencies
    bodies.extend(line for line in lines if not line.startswith("import "))

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    bundle = work / "Extensions.lean"
    bundle.write_text("".join(bodies))
    command = [lean, "-j1", "-M700", "-o", "Extensions.olean", bundle.name]
    r = subprocess.run(command, cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                       capture_output=True, text=True)
    if r.returncode:
        print(r.stdout + r.stderr, file=sys.stderr)
        raise SystemExit(128 - r.returncode if r.returncode < 0 else r.returncode)
    assert not r.stderr and (work / "Extensions.olean").is_file()
    for decl in declarations:
        line, = [line for line in r.stdout.splitlines() if "'" + decl + "'" in line]
        ax = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]+)\]", line)
        assert line.endswith("does not depend on any axioms") or (
            ax and set(ax.group(1).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"})
    record = dict(lean=version, command=command, sources=sources, suite_sha256=sha(bundle.read_bytes()),
                  exit_code=r.returncode, stdout=r.stdout, stderr=r.stderr, audited=declarations,
                  official_catalog_checker=False)
    receipt.write_text(json.dumps(record, indent=2) + "\n")
    print(r.stdout, end="")
