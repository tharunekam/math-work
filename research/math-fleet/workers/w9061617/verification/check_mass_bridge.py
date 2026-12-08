"""Kernel-check the conditional Chebyshev mass implication at both exact registered types."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess

root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
formal, upstream = root / "formal", root / "upstream"
work = root / "work" / "research/math-fleet/workers/w9061617"
result = root / "receipt"
result.mkdir(exist_ok=True)
loader = root / "loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
source = work / "analytic/MassFromSignedReduction.lean"
report = {"sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
          "worker": os.environ["GITHUB_SHA"],
          "fork": "ff993226cdfcdc5ee5390c16a973e897a2eb673d",
          "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
          "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
          "conditional": True, "steps": []}

def run(args, cwd, name):
    command = list(map(str, args))
    print(name, flush=True)
    proc = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    for label, data in (("stdout", proc.stdout), ("stderr", proc.stderr)):
        (result / (name + "." + label)).write_bytes(data)
    out = (proc.stdout + proc.stderr).decode("utf-8", "replace")
    report["steps"].append({"name": name, "command": command, "exit": proc.returncode})
    if proc.returncode or name in ("lean-version", "mass-bridge"):
        print(out[-10000:], flush=True)
    proc.check_returncode()
    return out

try:
    kernel = runpy.run_path(str(loader))
    kernel["TEMP"].mkdir(exist_ok=True)
    lean = kernel["toolchain"]()
    lake = lean.with_name("lake.exe")
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    report["lean"] = run([lean, "--version"], formal, "lean-version").strip()
    assert kernel["KERNEL"] in report["lean"]
    lock = json.loads((formal / "lake-manifest.json").read_text(encoding="utf-8"))
    assert next(p["rev"] for p in lock["packages"] if p["name"] == "mathlib") == report["mathlib"]
    for name, path in [("fork", upstream), ("formal", formal)]:
        assert run(["git", "rev-parse", "HEAD"], path, name + "-head").strip() == report[name]
    run([lake, "exe", "cache", "get"], formal, "mathlib-cache")
    src = source.read_text(encoding="utf-8")
    modules = {}
    for category, directory, prefix in [("OMAReductions", "reductions", "R_"), ("OMAStatements", "statements", "S_")]:
        (formal / category).mkdir(exist_ok=True)
        with (formal / "lakefile.toml").open("a", encoding="utf-8") as f:
            f.write('\n[[lean_lib]]\nname = "' + category + '"\n')
            f.write('globs = ["' + category + '.+"]\n')
            f.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        for path in (upstream / directory).glob("*.lean"):
            stem = re.sub(r"[^A-Za-z0-9_]", "_", path.stem)
            modules[category + "." + prefix + stem] = path

    pattern = re.compile(r"^import\s+((?:OMAReductions|OMAStatements)\.[A-Za-z_0-9]+)", re.M)
    staged = {}
    def stage(module):
        if module in staged:
            return
        path = modules[module]
        staged[module] = {"file": path.relative_to(upstream).as_posix(),
                          "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        target = formal / (module.replace(".", "/") + ".lean")
        shutil.copyfile(path, target)
        for dependency in pattern.findall(path.read_text(encoding="utf-8")):
            stage(dependency)
    imports = pattern.findall(src)
    assert len(imports) == 2
    for module in imports:
        stage(module)
    report["staged"] = staged
    run([lake, "build", *imports], formal, "registered-reductions")
    out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", source], formal, "mass-bridge")
    match = re.search(r"registered_mass_of_signed_reduction' depends on axioms:\s*\[([^\]]*)\]", out)
    assert match, out
    report["axioms"] = sorted(x.strip() for x in match[1].split(","))
    assert set(report["axioms"]) <= kernel["ALLOWED"], report["axioms"]
    report["exit_code"] = 0
finally:
    (result / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("MASS_BRIDGE_RECEIPT", json.dumps(report, ensure_ascii=True), flush=True)
