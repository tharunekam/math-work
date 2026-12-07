"""Pinned stock check linking actual Euclidean edges to singleton-deck counts."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

workspace = Path(os.environ["GITHUB_WORKSPACE"])
build = Path(os.environ["RUNNER_TEMP"]) / "bisector-build"
out = workspace / "bisector-results"
build.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)
packet = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/")
environ = dict(os.environ)
paths = [str(Path(s).resolve()) for s in environ.get("LEAN_PATH", "").split(os.pathsep) if s]
environ["LEAN_PATH"] = os.pathsep.join([str(build), *paths])

def commit(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()

expected = {"roots": "3d511299864e5cdb9d16ac6c45dfd546b9129b57",
            "upstream": "eaa7d9e2bb27066f8f2a5a5493a2b67039912812",
            "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "formal/.lake/packages/mathlib": "0df444a360eaa60ab8c11dca51a86af692955474"}
for folder, pin in expected.items():
    assert commit(workspace / folder) == pin

materials = [
    ("OMAStatements/S_erdos_132", workspace / "upstream/statements/erdos-132.lean"),
    ("CollinearRare", workspace / "roots" / packet / "lines/CollinearRare.lean"),
    ("TwelveSingletonCore", workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/TwelveSingletonCore.lean"),
    ("TwelveInputPalette", workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/geometry/TwelveInputPalette.lean"),
    ("TwelveBisectorProfiles", workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/TwelveBisectorProfiles.lean"),
    ("TwelvePhysicalCount", workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/geometry/TwelvePhysicalCount.lean"),
    ("TwelvePointwiseCharts", workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/geometry/TwelvePointwiseCharts.lean")]
deck = workspace / "evidence" / packet / "certificates/six-colour/twelve-singleton/lean"
finite = (["TwelveSingletonInputs"] + [f"TwelveSingletonBuckets{i:02d}" for i in range(30)] +
          ["TwelveSingletonIndex"] + [f"TwelveSingletonForward{i:02d}" for i in range(16)] +
          ["TwelveSingletonComplete"])
materials.extend((module,deck/(module+".lean")) for module in finite)
materials.append(("TwelvePhysicalJoin",deck.parent/"geometry/TwelvePhysicalJoin.lean"))
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version
receipt = {"lean": version, "source": commit(workspace / "evidence"), "pins": expected, "modules": {}}
for module, source in materials:
    dst = build / (module + ".lean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dst)
    cmd = ["lean", "-j1", "-o", module+".olean", module+".lean"]
    result = subprocess.run(cmd, cwd=build, env=environ, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    raw = result.stdout.decode(errors="replace")
    print(module, raw, "exit =", result.returncode, flush=True)
    (out / (dst.stem+".log")).write_text(raw)
    audits = {name: [v.strip() for v in used.split(",") if v.strip()] for name,used in
              re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", raw, re.M)}
    audits.update((name,[]) for name in re.findall(r"^'([^']+)' does not depend on any axioms",raw,re.M))
    clean = all(set(v) <= {"propext","Classical.choice","Quot.sound"} for v in audits.values())
    fixed = {"TwelveBisectorProfiles":3, "TwelveInputPalette":2, "TwelvePhysicalCount":7, "TwelvePointwiseCharts":3, "TwelvePhysicalJoin":1}
    if module in fixed:
        required = set(re.findall(r"^#print axioms ([\w.]+)",source.read_text(),re.M))
        clean = clean and len(required)==fixed[module] and required==set(audits)
    receipt["modules"][module] = {"sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                                   "command": cmd, "exit": result.returncode, "axioms": audits}
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    if result.returncode or not clean:
        raise SystemExit(1)
