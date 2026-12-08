"""Build the source-pinned Radix and altered-word Sidon proofs with native Lake."""
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
from pathlib import Path

root = Path.cwd().resolve()
formal = root / "formal"
evidence = root / "evidence"
results = root / "result"
stage = formal / "FleetPrimeSources"
stage.mkdir()
here = Path(__file__).resolve().parent
manifest = json.loads((here / "prime-density-sources.json").read_text())
modules = [m["name"] for m in manifest["modules"]]
source_info = {}
module_imports = {}
claims = {}
for item in manifest["modules"]:
    name = item["name"]
    src = evidence / os.environ["RESEARCH"] / f"{name}.lean"
    data = src.read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if oid != item["git_blob"]:
        raise ValueError(f"{name}: expected {item['git_blob']}, read {oid}")
    source_info[name] = {"git_blob": oid, "sha256": hashlib.sha256(data).hexdigest()}
    lines = data.decode().splitlines()
    imports = [m[1] for s in lines if (m := re.fullmatch(r"(?:(?:public|private|meta) )*import (\S+)", s.strip()))]
    module_imports[name] = [n for n in imports if n in modules]
    claims[name] = [s.partition("#print axioms ")[2].strip() for s in lines if s.startswith("#print axioms ")]
    namespace = {"PrimeDigits":"DenseSidon.PrimeDigits", "DyadicPrimeCount":"DenseSidon.PrimeCount"}.get(name)
    if namespace:
        claims[name] = [namespace + "." + c for c in claims[name]]
    if not claims[name]:
        raise ValueError(f"{name} has no declared axioms audit")
    (stage / src.name).write_bytes(data)

# Each original top-level module is a root in a disposable library. This makes
# Lake construct import artifacts for both modern 'module' files and old-style
# files, including the import-all artifacts needed by old-style consumers.
extra = '\n[[lean_lib]]\nname = "FleetPrimeSources"\nsrcDir = "FleetPrimeSources"\nroots = ' + json.dumps(modules)
extra += '''
[lean_lib.leanOptions]
autoImplicit = true
relaxedAutoImplicit = true
warningAsError = true
weak.linter.style.copyright.formalConjectures = false
weak.linter.style.namespace = false
weak.linter.style.stubs = false
weak.linter.style.openClassical = false
'''
with (formal / "lakefile.toml").open("a") as f:
    f.write(extra)
(results / "library-addition.toml").write_text(extra)
snapshot = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
(results / "input.json").write_text(json.dumps({"run_commit": snapshot, **manifest, "hashes":source_info}, indent=2))
outcomes = {}
approved = {"propext", "Classical.choice", "Quot.sound"}
def run(name, suffix, cmd):
    stem = results / f"{name}.{suffix}"
    p = subprocess.run(cmd, cwd=formal, capture_output=True)
    for ext, content in (("stdout", p.stdout), ("stderr", p.stderr)):
        Path(str(stem) + "." + ext).write_bytes(content)
    Path(str(stem) + ".command").write_text(shlex.join(cmd) + "\n")
    Path(str(stem) + ".exit").write_text(str(p.returncode) + "\n")
    if p.returncode:
        print((p.stdout + p.stderr).decode(errors="replace")[-15000:], flush=True)
    return p

def check(name):
    blocked = [n for n in module_imports[name] if not outcomes[n]["built"]]
    if blocked:
        return {"built":False, "verified":False, "blocked_by":blocked}
    p = run(name, "build", ["lake", "build", "+" + name + ":olean"])
    if p.returncode:
        return {"built":False, "verified":False, "build_exit":p.returncode}
    for setup in (formal / ".lake" / "build").rglob(name + ".setup.json"):
        shutil.copyfile(setup, results / (name + ".setup.json"))
        break
    audit = formal / (name + "Audit.lean")
    audit.write_text("import " + name + "\n\n" + "".join("#print axioms " + c + "\n" for c in claims[name]))
    cmd = ["lake", "env", "lean", "-j2", "-DElab.async=false", "-DwarningAsError=true", "--json", audit.name]
    p = run(name, "axioms", cmd)
    found = {}
    for line in p.stdout.decode().splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        body = msg.get("data", "")
        if not isinstance(body, str):
            continue
        m = re.search(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", body)
        if m:
            found[m[1]] = [s.strip() for s in (m[2] or "").split(",") if s.strip()]
    verified = p.returncode == 0 and set(found) == set(claims[name]) and all(set(deps) <= approved for deps in found.values())
    if not verified:
        print(p.stdout.decode(errors="replace")[-9000:], flush=True)
    return {"built":True, "verified":verified, "axioms_exit":p.returncode, "audited":found}

for name in modules:
    outcome = check(name)
    outcomes[name] = outcome
    print("PRIME_DENSITY_MODULE " + json.dumps({"module":name, **outcome}, separators=(",", ":")), flush=True)
    (results / "matrix.json").write_text(json.dumps(outcomes, indent=2) + "\n")
print("PRIME_DENSITY_FINAL " + json.dumps({m:outcomes[m] for m in ["ConcreteSidonDensity","SurvivorDensity"]}), flush=True)
raise SystemExit(0 if all(r["verified"] for r in outcomes.values()) else 1)
