"""Replay the real singleton Green-strip certificate with stock Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--output", type=Path, help="Directory to retain fresh kernel receipts")
    parser.add_argument("--local-defects", action="store_true",
                        help="Also verify the five local Green-response and physical pulse modules")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    reference = json.loads((source / "receipt.json").read_text())
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError("This replay requires the pinned Lean 4.33.1 compiler.")
    expected = {row["source"]: row["sha256"] for row in reference["prerequisites_and_conclusions"]}
    expected.update({row["file"]: row["source_sha256"] for row in reference["directed"]})
    checks = []
    with tempfile.TemporaryDirectory(prefix="rule30-green-") as tmp:
        work = Path(tmp)
        names = json.loads(subprocess.check_output(
            [os.sys.executable, "-I", str(source / "generate_deep_cut.py"), str(work), "--chunk", "1024"],
            text=True))
        if len(names) != 71 or names[-2:] != ["DeepCut71609", "DeepCutResult"]:
            raise RuntimeError("The generator did not produce the complete reachability chain.")
        modules = ["PairFlux", "FluxCore", "Flux16", "BoundedPairFlux", "ConcreteStrips",
                   "DeepRun", "PackedOrbit", "LeftSeed", "SeedFluxBasics", "SeedFluxLeft",
                   *names, "ActualSilentLeft", "DyadicAnd", "EdgeForcing", "InteriorCenter",
                   "NewtonFrontier", "NewtonMasks", "NewtonOrbit", "NewtonPhysical",
                   "ActualSilentRight", "SettledPhysical", "ActualSingletonStrips"]
        extension = source.parent / "local-defects"
        if args.local_defects:
            extra = json.loads((extension / "receipt.json").read_text())["modules"]
            modules.extend(Path(item["source"]).stem for item in extra)
            expected.update({item["source"]: item["source_sha256"] for item in extra})
        env = dict(os.environ, LEAN_PATH=str(work))
        for name in modules:
            filename = name + ".lean"
            target = work / filename
            if not target.is_file():
                location = source / filename
                if not location.is_file():
                    location = source.parent / filename
                if args.local_defects and not location.is_file():
                    location = extension / filename
                shutil.copyfile(location, target)
            digest = hashlib.sha256(target.read_bytes()).hexdigest()
            if digest != expected[filename]:
                raise RuntimeError("Source hash mismatch for " + filename)
            cmd = [args.lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", filename]
            verdict = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)
            diag = verdict.stdout
            print(name, verdict.returncode, flush=True)
            expected_names = re.findall(r"^#print axioms (\S+)", target.read_text(), re.M)
            audits = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", diag)
            obj = work / (name + ".olean")
            if (verdict.returncode or not obj.is_file() or obj.stat().st_size == 0 or
                    [n for n, _ in audits] != expected_names or
                    any(a and not set(a.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"} for _, a in audits) or
                    any(item in diag for item in ("warning:", "error:", "sorryAx"))):
                raise RuntimeError(filename + "\n" + diag)
            checks.append({"file": filename, "sha256": digest, "command": cmd, "exit": 0, "stdout": diag,
                           "olean_sha256": hashlib.sha256(obj.read_bytes()).hexdigest()})
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "receipt.json").write_text(json.dumps({"lean":version,"checks":checks}, indent=2)+"\n")


if __name__ == "__main__":
    main()
