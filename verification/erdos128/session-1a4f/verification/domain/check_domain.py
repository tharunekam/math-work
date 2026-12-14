"""Strict compilation, exact extraction audit, kernels, and literal target check."""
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
REPO = HERE.parents[4]
ROOT = REPO.parent
MODULES = ["Original.W160Mask", "Original.Interpolation", "Original.VegaDonors", "Domain"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compile-only", action="store_true")
    parser.add_argument("--output", type=Path, default=HERE / "attempt02")
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if (output / "verdict.json").exists():
        raise RuntimeError("Choose a fresh output directory; receipts are immutable")
    runtime = json.loads((ROOT / "runtime/local-env.json").read_bytes())
    build = output / "objects"
    build.mkdir(exist_ok=True)
    env = dict(os.environ)
    env.update({k: runtime[k] for k in ["PATH", "LEAN_PATH", "MATHLIB_CACHE_DIR"]})
    generic = HERE.parent / "generic/attempt01/objects"
    shutil.copytree(generic / "E128Session1a4f", build / "E128Session1a4f", dirs_exist_ok=True)
    env["LEAN_PATH"] = str(build) + os.pathsep + str(generic) + os.pathsep + env["LEAN_PATH"]
    receipt = {"status": "running", "scope": "Exact original D0 domain/symmetry bridge; concrete CheckTree remains an explicit parameter", "session_id": "sess-20261214-0603-1a4f", "stages": [], "sources": {}}

    def run(tag, command):
        start = time.monotonic()
        try:
            process = subprocess.run(command, cwd=build, env=env, capture_output=True, timeout=args.timeout)
        except subprocess.TimeoutExpired as exc:
            (output / (tag + ".stdout")).write_bytes(exc.stdout or b"")
            (output / (tag + ".stderr")).write_bytes(exc.stderr or b"")
            receipt["stages"].append({"tag": tag, "command": command, "exit_code": None,
                "outcome": "timeout", "timeout_seconds": args.timeout,
                "elapsed_seconds": round(time.monotonic() - start, 3)})
            raise
        (output / (tag + ".stdout")).write_bytes(process.stdout)
        (output / (tag + ".stderr")).write_bytes(process.stderr)
        receipt["stages"].append({"tag": tag, "command": command, "exit_code": process.returncode,
            "elapsed_seconds": round(time.monotonic() - start, 3),
            "stdout_sha256": hashlib.sha256(process.stdout).hexdigest(),
            "stderr_sha256": hashlib.sha256(process.stderr).hexdigest()})
        print(json.dumps(receipt["stages"][-1]), flush=True)
        if process.returncode:
            print(process.stdout.decode(errors="replace"), flush=True)
            print(process.stderr.decode(errors="replace"), flush=True)
            raise RuntimeError(tag + " failed")
        return process

    try:
        run("extract-audit", ["python", str(HERE / "extract_original.py"), "--check"])
        result = run("version", [runtime["compiler"], "--version"])
        receipt["lean_version"] = result.stdout.decode().strip()
        assert "4.33.1" in receipt["lean_version"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean_version"]
        for short in MODULES:
            module = "E128Session1a4f." + short
            rel = Path(module.replace(".", "/"))
            data = (REPO / "lemmas" / rel.with_suffix(".lean")).read_bytes()
            assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", data)
            target = build / rel.with_suffix(".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            receipt["sources"][module] = hashlib.sha256(data).hexdigest()
            result = run("compile-" + short, [runtime["compiler"], "-j1", "-DElab.async=false",
                "-DwarningAsError=true", "-o", str(rel.with_suffix(".olean")), str(rel.with_suffix(".lean"))])
            assert not re.search(rb"\b(?:error|warning):|sorryAx", result.stdout + result.stderr)
            if not args.compile_only:
                run("kernel-" + short, [runtime["kernel_checker"], "--verbose", module])
        expected = build / "DomainExpected.lean"
        expected.write_text("import E128Session1a4f.Domain\n" +
            "namespace E128Session1a4f.DomainExpected\n" +
            "open E128Session1a4f\n" +
            "theorem exact_type (tree : Compact.ProofTree 22)\n" +
            "    (checked : Compact.CheckTree Domain.baseSystem Domain.graph tree) :\n" +
            "    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) :=\n" +
            "  Domain.sparseOn_of_tree tree checked\n" +
            "#print axioms exact_type\n" +
            "#print axioms Domain.base_holds\n" +
            "#print axioms Domain.perm_rel\n" +
            "#print axioms Domain.sparseOn_of_ordered\n" +
            "end E128Session1a4f.DomainExpected\n")
        result = run("exact-target", [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", "DomainExpected.olean", "DomainExpected.lean"])
        assert not re.search(rb"\b(?:error|warning):|sorryAx", result.stdout + result.stderr)
        found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout.decode())
        for block in found:
            assert {s.strip() for s in block.split(",") if s.strip()} <= {"propext", "Classical.choice", "Quot.sound"}
        if not args.compile_only:
            run("kernel-exact-target", [runtime["kernel_checker"], "--verbose", "DomainExpected"])
        receipt["status"] = "strict_compile_passed" if args.compile_only else "passed"
    except Exception as exc:
        receipt["status"] = "failed"
        receipt["error"] = type(exc).__name__ + ": " + str(exc)
    finally:
        (output / "verdict.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"]}), flush=True)
    return 0 if receipt["status"] != "failed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
