"""Run each exact source with the pinned project's lake environment and record its verdict."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

source, project, results = (Path(v).resolve() for v in sys.argv[1:])
results.mkdir(parents=True, exist_ok=True)
work = results / "modules"
work.mkdir(exist_ok=True)
sieve = source.parent
archive = source / "menus" / "sun-square-pilot.tar.gz"
with tarfile.open(archive) as packet:
    for entry in packet:
        assert entry.isfile() and Path(entry.name).name == entry.name and entry.name.endswith(".lean")
        data = packet.extractfile(entry).read()
        (work / entry.name).write_bytes(data)

for name in ("FiniteSunUpper", "PrimeSquareGap", "PrimeSquareIndexEscape", "PrimeSquareResidue", "PrimeSquareDirichlet"):
    (work / (name+".lean")).write_bytes((source / (name+".lean")).read_bytes())
pratt = sieve.parent.parent / "consecutive-shifts/prefix-maximum/seven-primes/PrattCore.lean"
(work / "PrattCore.lean").write_bytes(pratt.read_bytes())
(work / "SquareCertificate.lean").write_bytes((sieve/"kernel/SquareCertificate.lean").read_bytes())
pilot = json.loads((source / "pilot-menu-native.json").read_text())
order = ["FiniteSunUpper", "PrimeSquareGap", "PrimeSquareIndexEscape", "PrimeSquareResidue", "PrimeSquareDirichlet",
         "FiniteSunMenu", *pilot["plan"]["kernel_order"], *pilot["plan"]["mathlib_order"]]
assert len(order) == len(set(order))
environment = dict(os.environ, LEAN_PATH=str(work)+os.pathsep+os.environ.get("LEAN_PATH",""))
version = subprocess.check_output(["lean","--version"], env=environment, text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
proofs = []
for name in order:
    cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean"]
    text = (work/(name+".lean")).read_bytes()
    src_sha = hashlib.sha256(text).hexdigest()
    result = subprocess.run(cmd, cwd=work, env=environment, capture_output=True)
    output = (result.stdout+result.stderr).decode()
    print(name, result.returncode, output, flush=True)
    proofs.append(dict(module=name, command=cmd, version=version, source_sha256=src_sha,
                       exit=result.returncode, output=output, cwd=str(work)))
    (results/"modules.json").write_text(json.dumps(proofs,indent=2)+"\n")
    if result.returncode: sys.exit(result.returncode)
    if "sorryAx" in output or "Lean.ofReduceBool" in output or "Lean.trustCompiler" in output:
        raise ValueError("Unapproved axiom in "+name)
assert len(proofs)==len(order)
for name in ("PrimeSquareDirichlet","SunMenu1732051Registered"):
    assert any(x["module"]==name and "depends on axioms" in x["output"] for x in proofs)
print("Checked",len(proofs),"modules, including both terminal theorems with Mathlib.")
