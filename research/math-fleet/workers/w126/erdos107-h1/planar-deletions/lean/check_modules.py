"""Elaborate the generated modules in order and retain commands, hashes and outputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(base, project, result):
    result.mkdir(parents=True, exist_ok=True)
    for name in ("PlanarSupport", "TriangleBridge", "PlanarDeck"):
        shutil.copyfile(base / (name + ".lean"), project / (name + ".lean"))
    order = (project / "order.txt").read_text().splitlines()
    env = dict(os.environ, LEAN_PATH=str(project.resolve()), LEAN_NUM_THREADS="1")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError(version)
    (result / "version.txt").write_text(version + "\n")
    print(version, flush=True)
    rows = []
    for name in order:
        source = project / (name + ".lean")
        output = project / (name + ".olean")
        cmd = ["lean", "--json", "-o", output.name, source.name]
        started = time.monotonic()
        run = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        (result / (name + ".stdout")).write_text(run.stdout)
        (result / (name + ".stderr")).write_text(run.stderr)
        diagnostics = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
        invalid = [d for d in diagnostics if d.get("severity") in ("warning", "error")]
        row = dict(module=name, command=cmd, source_sha256=digest(source), exit=run.returncode,
                   seconds=round(time.monotonic() - started, 3), diagnostics=len(diagnostics))
        if output.exists():
            row["olean_sha256"] = digest(output)
        rows.append(row)
        (result / "modules.json").write_text(json.dumps(rows, indent=2) + "\n")
        print(f"{name} exit={run.returncode} seconds={row['seconds']}", flush=True)
        if run.returncode or invalid or run.stderr or not output.exists():
            raise RuntimeError(name + "\n" + run.stdout + run.stderr)
        if name == "Sharpness":
            reports = [item["data"] for item in diagnostics if "depends on axioms" in str(item.get("data"))]
            if len(reports) != 1 or "W126Planar.sharpOnEveryLabel" not in reports[0]:
                raise RuntimeError("Missing final axiom report: " + repr(reports))
            used = reports[0].split("[")[-1].split("]")[0].replace("\n", "").split(",")
            if set(a.strip() for a in used) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("Unexpected axiom: " + repr(reports))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "project", "result"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    verify(args.base.resolve(), args.project.resolve(), args.result.resolve())
