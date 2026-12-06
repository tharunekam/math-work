"""Run the exact assembled Jacobsthal certificate against the canonical native Windows kernel."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path.cwd()
WORK = ROOT / "evidence/research/math-fleet/workers/w843"
SOURCE = WORK / "finite-next"
FORMAL = ROOT / "formal"
RESULT = ROOT / "results"


def import_file(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    RESULT.mkdir(exist_ok=True)
    cutoff = int(os.environ["W843_CUTOFF"])
    leaves = int(os.environ["W843_LEAVES"])
    source_commit = os.environ["GITHUB_SHA"]
    boot = import_file("canonical_environment", WORK / "late-primes/review/windows/canonical.py")
    utils = import_file("finite_checks", SOURCE / "review/windows/finite.py")
    report = {"cutoff": cutoff, "source": source_commit, "complete": False}
    try:
        if boot.head(ROOT / "evidence") != source_commit or boot.head(FORMAL) != boot.FORMAL_COMMIT:
            raise ValueError("source or canonical ref differs")
        if sha256((FORMAL / "lake-manifest.json").read_bytes()).hexdigest() != boot.MANIFEST_SHA:
            raise ValueError("canonical dependency manifest differs")
        if (FORMAL / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
            raise ValueError("canonical Lean version differs")
        loader_root = ROOT / "native-loader"
        if boot.head(loader_root) != boot.LOADER_COMMIT:
            raise ValueError("native loader checkout differs")
        loader = loader_root / boot.LOADER_PATH
        raw = loader.read_bytes()
        if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != boot.LOADER_BLOB:
            raise ValueError("native loader blob differs")
        native = import_file("fixed_native_assets", loader)
        native.TEMP.mkdir(parents=True)
        lean = native.toolchain()
        lake = lean.parent / "lake.exe"
        env = {**os.environ, "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"]}
        version = subprocess.check_output([str(lean), "--version"], text=True).strip()
        if boot.KERNEL not in version or "version 4.33.1" not in version:
            raise ValueError("native kernel differs")
        report.update(lean=version, formal=boot.FORMAL_COMMIT, mathlib=boot.MATHLIB_COMMIT)
        print(version, flush=True)
        boot.checked_command([lake, "exe", "cache", "get"], env, "mathlib-cache")
        for package in json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]:
            if package["type"] == "git" and boot.head(FORMAL / ".lake/packages" / package["name"]) != package["rev"]:
                raise ValueError("canonical package differs: " + package["name"])
        if boot.head(FORMAL / ".lake/packages/mathlib") != boot.MATHLIB_COMMIT:
            raise ValueError("Mathlib checkout differs")
        boot.checked_command([lake, "build", "FormalConjectures/ErdosProblems/687.lean"], env, "canonical-import")
        imported = FORMAL / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/687.olean"
        report["import_sha256"] = sha256(imported.read_bytes()).hexdigest()

        target = WORK / ("finite" + str(cutoff))
        certificate = RESULT / "certificate.json"
        witness = target / ("witness" + str(cutoff) + ".json")
        utils.run_python(SOURCE / "assemble-profiles.py", target, certificate)
        js = subprocess.check_output(["node", str(SOURCE / "replay-pair.mjs"), str(certificate), str(witness)])
        if js != (target / ("verified" + str(cutoff) + "-bigint.json")).read_bytes():
            raise ValueError("integer replay differs from archived evidence")
        (RESULT / "bigint.json").write_bytes(js)
        py = subprocess.check_output([sys.executable, "-X", "utf8", "-I", str(SOURCE / "replay-pair.py"),
                                      str(certificate), str(witness)])
        (RESULT / "integers.json").write_bytes(py)
        first, second = json.loads(js), json.loads(py)
        first["primorial"] = int(first["primorial"])
        first["consecutive_units"] = list(map(int, first["consecutive_units"]))
        digest = sha256(certificate.read_bytes()).hexdigest()
        if second.pop("certificate_sha256") != digest or first != second:
            raise ValueError("independent Python integer or certificate digest differs")
        if first["proof"]["leaves"] != leaves or first["proof"]["least_margin"] != 1:
            raise ValueError("unexpected leaf count or minimum margin")
        out, repeat = RESULT / "sources", ROOT / "repeat"
        for directory in (out, repeat):
            utils.run_python(SOURCE / "export.py", certificate, RESULT / "integers.json", directory)
        hashes = utils.generated_files(out)
        if hashes != utils.generated_files(repeat):
            raise ValueError("canonical Lean export is not reproducible")
        boot.save(RESULT / "generated-sha256.json", hashes)
        shutil.rmtree(repeat)
        objects = ROOT / "objects"
        boot.checked_command([lake, "env", sys.executable, "-X", "utf8", "-I",
                              SOURCE / "check.py", out, objects, RESULT], env, "proofs")
        accepted = json.loads((RESULT / "success.json").read_bytes())
        modules = (out / "modules.txt").read_text().splitlines()
        audit = import_file("named_assembled_audit", SOURCE / "review/windows/named_audit.py")
        result = audit.verify(cutoff, modules, json.loads((RESULT / "commands.json").read_bytes()), accepted,
                              lambda m: (out / (m + ".lean")).read_bytes(),
                              lambda m: (RESULT / (m + ".log")).read_text(encoding="utf-8"))
        boot.save(RESULT / "named-audit.json", result)
        report.update(complete=True, exit=0, exact_Y=first["Y"], leaves=leaves,
                      modules=len(modules), axiom_reports=result["reports"], certificate_sha256=digest)
        print("ACCEPTED_EXACT_INTERVAL", json.dumps(report, sort_keys=True), flush=True)
    finally:
        boot.save(RESULT / "runtime.json", report)


if __name__ == "__main__":
    main()
