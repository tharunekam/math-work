"""Replay the frozen bounded-support proofs using an installed, pinned native Lean."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import traceback
from pathlib import Path

SOURCE = "58135c86eae8b4b5a3debd0f67393533720f7f23"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# The order is topological. Each row binds the exact bytes and every public theorem.
MODULES = {
    "ResidualEulerFiniteness": ("593b41abf81e3b2f19f07033c33d1a7485c2133284a2fdfbeb4f12678ed7b083",
        "ResidualEulerFiniteness", "finite_tuple_products finite_bounded_products"),
    "ResidualBalance": ("0aba3a80b9050e103873c4a8c09dd724cec442155ac9f51d4f43decfea5c318e",
        "ResidualCardinality", "binaryWeight_strictMono weight_of_residual_balance"),
    "ResidualBoundedCardinality": ("53e11e1dc8370216547e8b3b5071e45a639d53e99a768b546f5241ee461f627d",
        "ResidualCardinality", "finite_of_card_bound infinite_forces_large_witnesses"),
    "ResidualEffectiveBound": ("a24a5655074dd940d7cd49c2f99cc13ceae901999f997621a100e44157562f83",
        "ResidualEffectiveBound", "numerator_pos denominator_le product_loss exists_small_factor"),
    "ResidualEffectiveConclusion": ("996e79bd3ebe7139293c2769ba6d28dd0ae3eae04c6a1cc2655909b661dcc2fd",
        "ResidualEffectiveBound", "cap_mono twice_le_cap strip_factor empty_parameter_bound parameter_bound dyadic_bound"),
    "ResidualSharpBound": ("9c3a6221d662f091986b2bacf62543c34e4414e3ba0545b072e44043fd5aaf24",
        "ResidualEffectiveBound", "le_envelope sharp_parameter_bound"),
    "ResidualFixedInterval": ("cfc85447e6eab4800587b3d6ef590757e1b763919bfb9995fbc69c2e77f7281d",
        "ResidualEffectiveBound", "least_factor_interval least_factor_division_interval"),
    "ResidualEffectiveApplication": ("a3d4ee47b52c57b17f501b293ba41d1b0bf507fcb02d76d9cf2bcf3dd7aa2c9c",
        "ResidualCardinality", "list_realization effective_finset_bound sharp_finset_bound"),
    "ResidualClosedBound": ("3f98f18d8c554bcc18ca7a3f16ae8ca41d051cc9671f0ea912b9c8c11190ddcb",
        "ResidualEffectiveBound", "scaled_envelope closed_parameter_bound"),
    "ResidualOddCore": ("f4d8d26a4cf1de0e6d09b412c21ba1fcf6de45998e0b284084b8e8dd7d5d2565",
        "ResidualOddCore", "odd_core_cutoff odd_core_closed"),
}


def digest(path):
    with path.open("rb") as data:
        h = hashlib.sha256()
        for block in iter(lambda: data.read(1024 * 1024), b""):
            h.update(block)
        return h.hexdigest()


def save(report, output):
    path = output / "verdict.json"
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temp.replace(path)


def copy_sources(repo, out, report):
    head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if head != SOURCE:
        raise ValueError(f"Unexpected proof checkout {head}")
    for module, (expect, _, _) in MODULES.items():
        path = out / "inputs" / (module + ".lean")
        shutil.copyfile(repo / "lemmas" / path.name, path)
        actual = digest(path)
        report["sources"][module] = {"path": "lemmas/" + path.name, "sha256": actual}
        if actual != expect:
            raise ValueError(f"Input mismatch for {module}: {actual}")


def read_axioms(output, names):
    found = {}
    for line in output.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line.strip())
        if not m or m[1] in found:
            raise ValueError(f"Unexpected axiom report {line!r}")
        axioms = m[2].split(", ") if m[2] else []
        if set(axioms) - ALLOWED:
            raise ValueError(f"Unapproved axiom for {m[1]}: {axioms}")
        found[m[1]] = axioms
    if set(found) != set(names):
        raise ValueError(f"Expected {sorted(names)}, received {sorted(found)}")
    return found


def verify(out, report):
    inputs, objects, logs = [out / folder for folder in ("inputs", "objects", "logs")]
    formal = Path.cwd()
    lean = Path(os.environ["NATIVE_LEAN"]).resolve(strict=True)
    checker = lean.with_name("leanchecker" + lean.suffix).resolve(strict=True)
    roots = [objects] + [Path(s).resolve() for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
    # lake env may supply relative search roots. Resolve them before changing cwd.
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1")
    roots.append(lean.parent.parent / "lib" / "lean")

    def run(label, command, cwd=inputs):
        command = [str(item) for item in command]
        start = time.monotonic()
        path = logs / (label + ".log")
        with path.open("wb") as stream:
            proc = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
        data = path.read_text(encoding="utf-8", errors="replace").strip()
        report["checks"].append({"name": label, "argv": command, "status": proc.returncode,
                                 "seconds": round(time.monotonic()-start, 2), "log_sha256": digest(path)})
        save(report, out)
        print(f"{label}: {proc.returncode}", flush=True)
        if proc.returncode:
            print(data[-4000:], flush=True)
            raise RuntimeError(f"{label} exited {proc.returncode}")
        return data

    if LEAN not in run("version", [lean, "--version"]):
        raise ValueError("Native compiler commit mismatch")
    for name, repo, expected in (("formal", formal, FORMAL), ("mathlib", formal / ".lake/packages/mathlib", MATHLIB)):
        if run(name, ["git", "rev-parse", "HEAD"], repo) != expected:
            raise ValueError(f"{name} checkout mismatch")
    if (formal / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1" or digest(formal / "lake-manifest.json") != MANIFEST:
        raise ValueError("Frozen formal-conjectures manifest/toolchain mismatch")
    report["executables"] = {p.name: digest(p) for p in (lean, checker)}
    modules = report["modules"]
    for module, (expected, ns, declarations) in MODULES.items():
        entry = modules[module] = {"compiled": False, "kernel": False, "axioms": {}, "errors": []}
        source = inputs / (module + ".lean")
        if digest(source) != expected:
            raise ValueError(f"Prepared input hash mismatch: {module}")
        text = source.read_text(encoding="utf-8")
        if re.findall(r"^theorem (\w+)", text, re.M) != declarations.split():
            raise ValueError(f"Public theorem inventory changed: {module}")
        imports = re.findall(r"^import ([\w.]+)$", text, re.M)
        blocked = [imp for imp in imports if imp in MODULES and not modules[imp]["compiled"]]
        if blocked:
            entry["errors"].append(f"Unavailable compiled dependencies: {blocked}")
            save(report, out)
            continue
        try:
            entry["direct_imports"] = imports
            for imp in imports:
                if imp in report["import_objects"]:
                    continue
                rel = Path(*imp.split(".")).with_suffix(".olean")
                obj = next((root / rel for root in roots if (root / rel).is_file()), None)
                if obj is None:
                    raise FileNotFoundError(f"Missing imported object: {imp}")
                report["import_objects"][imp] = {p.name: digest(p) for p in
                    [obj, obj.with_suffix(".olean.private"), obj.with_suffix(".olean.server"), obj.with_suffix(".ir")] if p.is_file()}
            run("compile-" + module, [lean, "-j1", "-DwarningAsError=true", "-o", objects / (module + ".olean"), source.name])
            entry["objects"] = {p.name: digest(p) for p in sorted(objects.glob(module + ".*"))}
            if module + ".olean" not in entry["objects"]:
                raise FileNotFoundError(f"No module object for {module}")
            entry["compiled"] = True
        except (OSError, RuntimeError) as exc:
            entry["errors"].append(str(exc))
            save(report, out)
            continue
        try:
            run("kernel-" + module, [checker, module])
            entry["kernel"] = True
        except (OSError, RuntimeError) as exc:
            entry["errors"].append(str(exc))
        names = [ns + "." + name for name in declarations.split()]
        audit = inputs / ("Audit" + module + ".lean")
        audit.write_bytes(("import " + module + "\n" + "".join("#print axioms " + name + "\n" for name in names)).encode())
        try:
            raw = run("axioms-" + module, [lean, "-j1", "-DwarningAsError=true", audit.name])
            entry["axioms"] = read_axioms(raw, names)
        except (OSError, RuntimeError, ValueError) as exc:
            entry["errors"].append(str(exc))
        save(report, out)
    report["axiom_count"] = sum(len(v["axioms"]) for v in modules.values())
    report["success"] = all(m["compiled"] and m["kernel"] and not m["errors"] for m in modules.values()) and report["axiom_count"] == 27


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "verify"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--repo", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    for name in ("inputs", "objects", "logs"):
        (out / name).mkdir(exist_ok=True, parents=True)
    if args.phase == "prepare":
        report = {"source_commit": SOURCE, "driver_commit": os.environ.get("GITHUB_SHA"), "run": os.environ.get("GITHUB_RUN_ID"),
                  "formal_commit": FORMAL, "mathlib_commit": MATHLIB, "lean_commit": LEAN, "lake_manifest_sha256": MANIFEST,
                  "prepared": False, "success": False, "checks": [], "modules": {}, "sources": {}, "import_objects": {}}
    else:
        report = json.loads((out / "verdict.json").read_text(encoding="utf-8"))
    try:
        if args.phase == "prepare":
            if args.repo is None:
                raise ValueError("--repo is required to prepare")
            copy_sources(args.repo.resolve(), out, report)
            report["prepared"] = True
        else:
            if not report["prepared"]:
                raise ValueError("Prepared source snapshot missing")
            verify(out, report)
    except Exception:
        report["error"] = traceback.format_exc()
        print(report["error"], file=sys.stderr)
    finally:
        save(report, out)
    return 0 if report.get("success" if args.phase == "verify" else "prepared") else 1


if __name__ == "__main__":
    sys.exit(main())
