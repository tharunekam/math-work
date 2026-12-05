"""Compile the W104 auxiliary Lean modules in the pinned, initialized environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

runs = Path(__file__).resolve().parent
results = Path(sys.argv[1]).resolve()
receipt_dir = results / "w104-auxiliaries"
receipt_dir.mkdir(exist_ok=True)
compiler = json.loads((results / "compiler.json").read_text())["path"]
dependency_path = (results / "lean-path.stdout.log").read_text().strip()
modules = {
    "derivative-moments": [
        "PairMomentGap", "FibreEnumeration", "FibreMomentCriterion",
        "PackedDerivative", "Packed42Witness", "SlicePigeonhole", "ReflectedBudget",
        "DerivativeMoments", "FourSubmasks",
    ],
    "fixed-exponents": ["CompatibleDegree", "CubicFixedOutput"],
    "quadratic-census/two-q-plus-three": ["SliceObstruction", "AntipodalParameters", "CubicBaseFour", "ProjectiveRoots"],
    "quadratic-census/cubic-lcm": ["SupportGluing"],
}
allowed_axioms = {"Quot.sound", "propext", "Classical.choice"}
failed = []
with tempfile.TemporaryDirectory() as directory:
    stage = Path(directory)
    environment = {**os.environ, "LEAN_PATH": f"{stage}{os.pathsep}{dependency_path}"}
    for group, names in modules.items():
        for name in names:
            source = runs / group / f"{name}.lean"
            source_copy = stage / source.name
            shutil.copy2(source, source_copy)
            command = [compiler, "-j1", "-o", f"{name}.olean", source.name]
            process = subprocess.run(command, cwd=stage, env=environment,
                                     capture_output=True, text=True, timeout=600)
            stdout, stderr = process.stdout, process.stderr
            (receipt_dir / f"{name}.stdout").write_text(stdout)
            (receipt_dir / f"{name}.stderr").write_text(stderr)
            declarations = re.findall(r"^#print axioms (\S+)", source.read_text(), re.MULTILINE)
            reports = {decl: [x.strip() for x in ax.split(",") if x.strip()]
                       for decl, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", stdout)}
            reports.update({decl: [] for decl in
                            re.findall(r"'([^']+)' does not depend on any axioms", stdout)})
            def printed_once(request):
                return sum(1 for full in reports if full == request or full.endswith("." + request)) == 1
            accepted = (process.returncode == 0 and (stage / f"{name}.olean").is_file()
                        and bool(declarations) and len(reports) == len(declarations)
                        and all(printed_once(request) for request in declarations)
                        and all(set(axs) <= allowed_axioms for axs in reports.values()))
            evidence = {"file": source.relative_to(runs).as_posix(),
                        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                        "command": command, "exit_code": process.returncode, "accepted": accepted,
                        "axioms": reports, "lean_version": (results / "lean-version.stdout.log").read_text().strip(),
                        "scope": "auxiliary", "root_proved": False}
            (receipt_dir / f"{name}.json").write_text(json.dumps(evidence, indent=2) + "\n")
            print(f'{name}: {len(reports)} reports, accepted={accepted}', flush=True)
            if not accepted:
                print(stdout + stderr, flush=True)
                failed.append(name)
if failed:
    raise SystemExit("Auxiliary verification failed for " + ", ".join(failed))
