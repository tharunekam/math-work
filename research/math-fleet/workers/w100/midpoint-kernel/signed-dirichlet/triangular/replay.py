"""Rebuild and freshly import all-order triangularity for Jones's signed forcing recursion."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE = "e32a07c99d390a54df3201296e77a58c0c1d1e50b171bbc707557706e276de25"
FAMILY = "EuclideanMidpointRigidity.Jet"
TABLE = FAMILY + ".DirichletTables"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def slice_source(raw, deps, first, last):
    body = "".join(raw[first - 1:last])
    # Cross-module references use the same short names made public for this replay.
    body = body.replace("private theorem ", "theorem ").replace("private def ", "def ")
    return ("".join("import " + dep + "\n" for dep in deps)
            + 'noncomputable section\nlocal notation "ℕ" => Nat\nlocal notation "ℚ" => Rat\n'
            + "namespace " + TABLE + "\nopen " + FAMILY + ".Tree (direction)\n"
            + "set_option Elab.async false\nset_option maxHeartbeats 5000000\n"
            + "set_option maxRecDepth 100000\n" + body + "\nend " + TABLE + "\n")


def sources(source):
    prefix, marker, _ = source.partition("namespace " + TABLE + "\n")
    if not marker:
        raise ValueError("Signed Dirichlet namespace is missing")
    lines = source.splitlines(keepends=True)
    yield "SignedDirichletAlgebra", prefix
    yield "SignedTableLiterals", slice_source(lines, ["SignedDirichletAlgebra"], 203, 365)
    steps = []
    for n in range(2, 7):
        name = f"SignedStep{n}"
        first = 366 + 12 * (n - 2)
        yield name, slice_source(lines, ["SignedTableLiterals"], first, first + 11)
        steps.append(name)
    yield "SignedTablePaths", slice_source(lines, steps, 426, 442)
    for name in ("ForcingTriangular", "SignedForcingStatements"):
        yield name, (HERE / (name + ".lean")).read_text(encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="build directory for sources, objects and receipt")
    parser.add_argument("--lean", default="lean", help="pinned Lean executable")
    args = parser.parse_args()
    exe = shutil.which(args.lean)
    if exe is None:
        raise SystemExit("Lean executable not found")
    lean = str(Path(exe).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if PIN not in version:
        raise SystemExit("Expected Lean commit " + PIN)
    source = (HERE.parent / "FullSignedDirichlet.lean").read_bytes()
    if digest(source) != SOURCE:
        raise SystemExit("The signed Dirichlet source does not match the pin")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out))
    record = {"lean_version": version, "dirichlet_source_sha256": SOURCE, "modules": []}
    for name, body in sources(source.decode("utf-8")):
        src, obj = out / (name + ".lean"), out / (name + ".olean")
        src.write_text(body, encoding="utf-8")
        start = time.monotonic()
        command = [lean, "-j1", "-s", "65536", "-o", obj.name, src.name]
        proc = subprocess.run(command, cwd=out, env=env, capture_output=True, text=True)
        if proc.returncode:
            raise SystemExit(f"{name} ended with status {proc.returncode}\n" + proc.stdout + proc.stderr)
        data = obj.read_bytes()
        if not data.startswith(b"olean"):
            raise SystemExit("Empty or incomplete object: " + obj.name)
        record["modules"].append({"name": name, "source_sha256": digest(src.read_bytes()),
                                  "olean_sha256": digest(data), "olean_bytes": len(data),
                                  "build_seconds": round(time.monotonic() - start, 3)})
        print(name, len(data), flush=True)
    names = ([FAMILY + "." + n for n in ("positive_composition_member_lt", "forcing_agrees_below", "forcing_on_prefix")]
             + [TABLE + ".triangular_force" + str(n) for n in range(2, 7)])
    audit = "import SignedForcingStatements\n" + "".join("#print axioms " + n + "\n" for n in names)
    start = time.monotonic()
    proc = subprocess.run([lean, "-j1", "--stdin"], input=audit, cwd=out, env=env,
                          capture_output=True, text=True)
    found = {name: {a.strip() for a in axioms.split(",") if a.strip()} for name, axioms in
             re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)}
    if proc.returncode or set(found) != set(names) or any(x - ALLOWED for x in found.values()):
        raise SystemExit(f"Fresh import ended with status {proc.returncode}\n" + proc.stdout + proc.stderr)
    record["fresh_import"] = {"stdin": audit, "stdout": proc.stdout, "stderr": proc.stderr,
                              "exit_code": proc.returncode, "seconds": round(time.monotonic() - start, 3),
                              "axioms": {n: sorted(v) for n, v in found.items()}}
    (out / "receipt.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(proc.stdout, end="")


if __name__ == "__main__":
    main()
