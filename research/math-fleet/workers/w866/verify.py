"""Compile the worker sources and retain every command, log, hash and axiom report."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

worker, formal, original, dest = map(lambda p: Path(p).resolve(), sys.argv[1:5])
scope = sys.argv[5] if len(sys.argv) > 5 else 'harmonic'
assert scope in {'harmonic', 'rulers', 'bands'}
dest.mkdir(parents=True, exist_ok=True)
out = dest / "oleans"
out.mkdir(exist_ok=True)
inputs = original / "research/math-fleet/workers/w91/runs/20261205-erdos30/lower"
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

pins = {"predecessor": git(original, "rev-parse", "HEAD"), "formal": git(formal, "rev-parse", "HEAD"),
        "mathlib": git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD")}
assert pins == {"predecessor": "efc9ee8a0ed9a62b872e402a3a81a144dfc70920",
                "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
                "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474"}
lean = subprocess.check_output(["which", "lean"], text=True).strip()
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version, version
paths = [out, formal / ".lake/build/lib/lean"]
paths.extend(p / ".lake/build/lib/lean" for p in sorted((formal / ".lake/packages").iterdir()) if p.is_dir())
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
steps = []
record = {"source": os.environ["GITHUB_SHA"], "workflow_run": os.environ["GITHUB_RUN_ID"], "pins": pins,
          "lean": version, "steps": steps, "scope": scope,
          "full_prize_proved": False, "outcome": "running"}
axiom_names = {"propext", "Classical.choice", "Quot.sound"}
roots = ["HarmonicDoubling", "SingerBoundary", "CyclicBoundary", "BoseChowlaField", "CanonicalLindstrom",
         "SidonDoublingLoss", "HarmonicGuard"]
worker_modules = {"HarmonicDoubling", "SidonDoublingLoss", "HarmonicGuard"}
guard = "HarmonicGuard"
audit_prefix = "W866.HarmonicDoubling."
audit_names = ["telescope", "orbit_at_scale", "orbit_contribution", "finite_prime_mass",
               "not_summable_lossRate", "sidon_doubling_losses", "sidon_finite_prime_mass"]
if scope == "rulers":
    worker = worker / "rulers"
    inputs = inputs / "prime-row-stress"
    guard = "CropGuard"
    audit_prefix = "W866.SidonCrops."
    audit_names = ["checks_sound", "all_sizes", "shifted_sidon_bound", "continued_sidon_bound"]
    roots = (["SortedSidonCertificate", "RowSidonCertificate", "CropBounds"] +
             sorted(p.stem for p in worker.glob("Rulers*.lean")) +
             sorted(p.stem for p in worker.glob("CropRange*.lean")) + ["CertifiedIntervals", guard])
    worker_modules = set(roots[2:])
    import importlib.util
    spec = importlib.util.spec_from_file_location("render_rulers", worker / "render_rulers.py")
    renderer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(renderer)
    rendered = renderer.render(json.loads((worker / "explicit-rulers.json").read_bytes()))
    assert set(rendered) == worker_modules - {"CropBounds", guard}
    for name, contents in rendered.items():
        assert (worker / (name + ".lean")).read_text() == contents, name
    subprocess.run(["node", str(worker / "replay-rulers.mjs"), str(worker / "explicit-rulers.json")], check=True)
if scope == "bands":
    worker = worker / "bands"
    guard = "SidonPositiveMeasure"
    audit_prefix = "W866.PrimeBands."
    audit_names = ["band_surplus", "one_band_mass", "finite_mass", "not_summable_below_five_fourths",
                   "sidon_surplus_reciprocals", "sidon_finite_band_mass"]
    source_order = ["UpstreamSinger707","Singer707Ruler","SingerCyclicLags","WindowOscillation","SingerBoundary","WindowApplication","EmptyArcLift","CyclicBoundary","BoseChowlaField","CyclicWindowLower","PrimePowerIntervals","CyclicGapCropCore","CanonicalLindstrom","SingerElementaryInterval"]
    roots = ["PrimeBands", *source_order, guard]
    worker_modules = {"PrimeBands", guard}
    subprocess.run([sys.executable, str(worker / "replay_bands.py")], check=True)
for mod in roots:
    path = (worker if mod in worker_modules else inputs) / (mod + ".lean")
    cmd = [lean, "-j1", "-M6144", "--root=" + str(path.parent), "-o", str(out / (mod + ".olean")), str(path)]
    print("+", *cmd, flush=True)
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    print(proc.stdout, end="", flush=True)
    (dest / (mod + ".log")).write_text(proc.stdout)
    step = {"module": mod, "command": cmd, "source_sha256": digest(path), "git_blob": git(path.parent, "hash-object", str(path)),
            "stdout": proc.stdout, "exit": proc.returncode}
    steps.append(step)
    ok = proc.returncode == 0 and not re.search(r"(?:warning|error):", proc.stdout, re.I)
    if ok:
        step["olean_sha256"] = digest(out / (mod + ".olean"))
    if mod == guard and ok:
        audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
        required = {audit_prefix + name for name in audit_names}
        ok = {name for name, _ in audits} == required and all(
            {x.strip() for x in ax.split(",")} <= axiom_names for _, ax in audits)
        step["axioms"] = audits
        record["outcome"] = "accepted" if ok else "rejected"
    if not ok:
        record["outcome"] = "rejected"
    (dest / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
    if not ok:
        sys.exit(1)
print(json.dumps(record, indent=2))
