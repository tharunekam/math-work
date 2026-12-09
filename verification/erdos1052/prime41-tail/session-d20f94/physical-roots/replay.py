"""Verify the recorded native checks, optionally replaying them against the two prior builds."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parents[4] / "lemmas"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "Repeated41TailCatalogueThresholdD20",
    "Repeated41TailPhysicalExponentD20",
    "Repeated41TailCatalogueRootWitnessD20",
    "Repeated41TailTwoCatalogueRootsD20",
    "Repeated41TailDistinctRootSetsD20",
    "Repeated41TailPrimeIndexOrderD20",
]


def digest(data):
    return sha256(data).hexdigest()


def named_audits(module, source, output):
    declared = set(re.findall(r"^#print axioms (\w+)$", source, re.M))
    actual = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", output):
        if name.startswith(module + "."):
            short = name[len(module) + 1:]
            if short in actual:
                raise ValueError(f"Repeated axiom report for {name}")
            actual[short] = {item.strip() for item in axioms.split(",")}
    if not declared or set(actual) != declared or any(not names <= ALLOWED for names in actual.values()):
        raise ValueError(f"Unexpected named axiom audit for {module}")
    return len(actual)


def read_record(module):
    source = (SOURCES / (module + ".lean")).read_bytes()
    record = json.loads((HERE / (module + ".json")).read_text())
    if (record["module"], record["complete"], record["lean_commit"], record["mathlib_commit"],
        record["source_sha256"]) != (module, True, PIN, MATHLIB, digest(source)):
        raise ValueError(f"Source or environment mismatch for {module}")
    if not re.fullmatch("[0-9a-f]{64}", record["object_sha256"]):
        raise ValueError(f"Missing compiled object digest for {module}")
    compile_args = ["lean", "--root=.", "-j1", "-DElab.async=false", "-M3100",
                    "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
    for name, expected in (("compiler", compile_args), ("kernel", ["leanchecker", "-v", module])):
        step = record[name]
        if (step["command"], step["exit"], step["log_sha256"]) != (
                expected, 0, digest(step["stdout_stderr"].encode())):
            raise ValueError(f"Invalid {name} receipt for {module}")
    count = named_audits(module, source.decode(), record["compiler"]["stdout_stderr"])
    return source, record, count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--replay", metavar=("RESIDUAL", "CATALOGUE", "MATHLIB", "OUTPUT"),
                     type=Path, nargs=4,
                     help="paths to the 22-module residual build, 15-module catalogue build, pinned Mathlib checkout, and a fresh build")
    args = cli.parse_args()
    records = [(name, *read_record(name)) for name in MODULES]
    print(f"{len(records)} source-hash-bound compiler/kernel receipts, {sum(r[3] for r in records)} named audits")
    if not args.replay:
        return
    residual, catalogue, mathlib, output = (p.resolve() for p in args.replay)
    current_mathlib = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    if current_mathlib != MATHLIB or PIN not in subprocess.check_output(["lean", "--version"], text=True):
        raise ValueError("Pinned toolchain and Mathlib are required")
    for obj in [residual / "Repeated41TailTrillionPrimesD20.olean",
                catalogue / "Support53791Catalogue.olean"]:
        if not obj.is_file():
            raise FileNotFoundError(obj)
    path = [str(output), str(residual), str(catalogue)]
    path += [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(path), LEAN_NUM_THREADS="1")
    output.mkdir(exist_ok=True, parents=True)
    if any(output.iterdir()):
        raise ValueError("Use an empty output directory")
    for module, source, record, count in records:
        shutil.copyfile(SOURCES / (module + ".lean"), output / (module + ".lean"))
        for step in ("compiler", "kernel"):
            result = subprocess.run(record[step]["command"], cwd=output, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (output / (module + "." + step + ".log")).write_bytes(result.stdout)
            if result.returncode:
                print(result.stdout.decode())
                raise SystemExit(result.returncode)
            if step == "compiler":
                named_audits(module, source.decode(), result.stdout.decode())
        print(f"{module}: {count} named audits; kernel replay passed", flush=True)


if __name__ == "__main__":
    main()
