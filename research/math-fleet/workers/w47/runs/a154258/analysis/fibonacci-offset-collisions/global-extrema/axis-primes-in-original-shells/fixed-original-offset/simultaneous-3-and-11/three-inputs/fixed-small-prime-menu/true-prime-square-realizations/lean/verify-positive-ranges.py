"""Check the additive positive range export for all 29 exact stored Lean profiles."""
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess

proof = pathlib.Path("proof").resolve()
formal = pathlib.Path("formal").resolve()
results = pathlib.Path("results").resolve()
results.mkdir(exist_ok=True)
profile = proof / "research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/simultaneous-3-and-11/three-inputs/fixed-small-prime-menu/true-prime-square-realizations/lean"
cert_pin = os.environ["SOURCE_PIN"]
def run(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True, stderr=subprocess.STDOUT).strip()
assert run(["git", "rev-parse", "HEAD"], proof) == cert_pin
assert run(["git", "rev-parse", "HEAD"], formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert run(["git", "rev-parse", "HEAD"], formal / ".lake/packages/mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
def digest(blob):
    return hashlib.sha256(blob).hexdigest()
receipt = {"source": cert_pin, "lean": run(["lean","--version"], formal),
           "mathlib": run(["git","rev-parse","HEAD"], formal / ".lake/packages/mathlib"),
           "mode": "full common dependencies, then byte-identical data declarations and added theorem per exact profile",
           "modules":[]}
original = proof / "research/math-fleet/workers/w47/runs/a154258/analysis"
dependencies = [
    original / "prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/KernelPratt.lean",
    original / "fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/fixed-original-offset/explicit-nonaxis-primes/lean/KnownOrder.lean",
    profile / "ShortProfile.lean",
]
def compile_source(name, full, active, theorem=None):
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",active)
    (formal / (name+".lean")).write_bytes(active)
    cmd=["lake","env","lean","-DwarningAsError=true","-o",".lake/build/lib/lean/"+name+".olean",name+".lean"]
    proc=subprocess.run(cmd,cwd=formal,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output={"name":name,"fullSourceSha256":digest(full),"checkedSourceSha256":digest(active),
            "command":cmd,"exit":proc.returncode,"stdout":proc.stdout}
    receipt["modules"].append(output)
    (results/"positive-range-receipt.json").write_text(json.dumps(receipt,indent=2))
    print(name,proc.returncode,proc.stdout,flush=True)
    if proc.returncode: raise SystemExit(proc.returncode)
    if theorem:
        m=re.search(r"'"+re.escape(theorem)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",proc.stdout,re.S)
        assert m is not None,(theorem,proc.stdout)
        assert {s.strip() for s in (m[1] or "").split(",") if s.strip()} <= {"propext","Classical.choice","Quot.sound"}
(formal/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
for source in dependencies:
    full = source.read_bytes()
    compile_source(source.stem,full,full)
for index in range(1,30):
    mod = f"TrueProfile{index:02d}"
    full = (profile / (mod+".lean")).read_bytes()
    prefix, remainder = full.split(b"theorem checked :", 1)
    _, start = remainder.split(b"theorem positive_short_conditions :", 1)
    proof_body, _ = start.split(b"#print axioms checked", 1)
    end = f"#print axioms positive_short_conditions\n\nend A154258.{mod}\n".encode()
    assert full.endswith(end)
    active = prefix+b"theorem positive_short_conditions :"+proof_body+end
    compile_source(mod,full,active,"A154258."+mod+".positive_short_conditions")
assert len(receipt["modules"])==32
