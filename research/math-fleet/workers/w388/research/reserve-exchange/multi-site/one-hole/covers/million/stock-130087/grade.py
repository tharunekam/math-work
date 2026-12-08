"""Independently rebuild the explicit simultaneous prime classes or verify the canonical Y bound."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time

EXPECTED_ARCHIVE = "e934d996adec3fdadcbed52573b005c42e344a049f3a57d5d59ed6168086e02b"
EXPECTED_VECTOR = "e2f392df3cc28735d7003005162216c40bb0fcfe7858a646d0fdcff5d83a35ff"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
APPROVED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def prepare(old, reserve, source, staging):
    archive = old / "769551-source-and-receipts.tar.gz"
    assert digest(archive) == EXPECTED_ARCHIVE
    with tarfile.open(archive) as packed:
        manifest = dict(line.split("  ", 1)[::-1] for line in packed.extractfile("SHA256SUMS").read().decode().splitlines())
        for name in ("CoverBlock.lean", "BitCover.lean"):
            member = "support/" + name
            result = staging / name
            result.write_bytes(packed.extractfile(member).read())
            assert digest(result) == manifest[member]
    vector = reserve / "at-130087.json"
    assert digest(vector) == EXPECTED_VECTOR
    mono = staging / "original-source.txt"
    subprocess.run(["node", str(old / "generate-bit.cjs"), str(vector), str(mono), "4096"], check=True)
    subprocess.run([sys.executable, "-I", str(source / "split.py"), str(mono), str(staging), "1"], check=True)
    for name, directory in [("PrimeProgressions", old), ("PrimeCover1000566", source), ("Canonical1000566", source)]:
        shutil.copyfile(directory / (name + ".lean"), staging / (name + ".lean"))


def check(name, staging, receipts, lean, version):
    source = staging / (name + ".lean")
    obj = staging / (name + ".olean")
    expected = len(re.findall(r"(?m)^#print axioms ", source.read_text(encoding="utf-8")))
    command = [lean, "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "--json"]
    if not name.startswith("Canonical"):
        command.append("-M2400")
    command.extend(["--root=" + str(staging), "-o", str(obj), str(source)])
    env = dict(os.environ)
    imports = [str(Path(part).resolve()) for part in env.get("LEAN_PATH", "").split(os.pathsep) if part]
    env["LEAN_PATH"] = os.pathsep.join([str(staging), *imports])
    start = time.monotonic()
    run = subprocess.run(command, cwd=staging, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    transcript = receipts / (name + ".jsonl")
    transcript.write_bytes(run.stdout)
    if run.returncode:
        print(f"{name}: stock exit {run.returncode}", flush=True)
        print(run.stdout.decode("utf-8", errors="replace"), flush=True)
    accepted = False
    reports = []
    try:
        # An aborted Lean process may print plain text. Its complete raw output is saved above.
        messages = [json.loads(line) for line in run.stdout.splitlines() if line] if run.returncode == 0 else []
        for item in messages:
            assert item["severity"] == "information"
            if "axioms" in item["data"]:
                message = item["data"]
                assert "does not depend on any axioms" in message or "depends on axioms:" in message
                names = {a for group in re.findall(r"\[([^\]]+)\]", message) for a in group.split(", ")}
                assert names <= APPROVED
                reports.append(message)
        accepted = run.returncode == 0 and obj.is_file() and obj.stat().st_size > 0 and len(reports) == expected
    finally:
        row = {"module": name, "source_sha256": digest(source), "output_sha256": digest(obj) if obj.exists() else None,
               "stdout_sha256": digest(transcript), "argv": command, "exit": run.returncode, "accepted": accepted,
               "elapsed_seconds": round(time.monotonic() - start, 3), "audits": reports, "lean": version}
        write_json(receipts / (name + ".json"), row)
    print(name, run.returncode, accepted, flush=True)
    if not accepted:
        raise RuntimeError(f"Stock kernel check failed for {name}")


def main():
    args = argparse.ArgumentParser()
    args.add_argument("mode", choices=("core", "canonical"))
    args.add_argument("old", type=Path)
    args.add_argument("reserve", type=Path)
    args.add_argument("source", type=Path)
    args.add_argument("stage", type=Path)
    args.add_argument("receipts", type=Path)
    conf = args.parse_args()
    stage = conf.stage.resolve()
    receipts = conf.receipts.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    receipts.mkdir(parents=True, exist_ok=True)
    lean = shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert PIN in version
    def verify(name):
        check(name, stage, receipts, lean, version)
    if conf.mode == "canonical":
        assert json.loads((receipts / "PrimeCover1000566.json").read_text())["accepted"]
        shutil.copyfile(conf.source / "CanonicalSmallDivisorCover.lean", stage / "CanonicalSmallDivisorCover.lean")
        verify("CanonicalSmallDivisorCover")
        verify("Canonical1000566")
        return
    prepare(conf.old.resolve(), conf.reserve.resolve(), conf.source.resolve(), stage)
    manifest = json.loads((stage / "slices.json").read_bytes())
    assert all(digest(stage / name) == want for name, want in manifest["sources"].items())
    shutil.copyfile(stage / "slices.json", receipts / "slices.json")
    for name in ["CoverBlock", "BitCover", "PrimeProgressions", manifest["order"][0]]:
        verify(name)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as workers:
        list(workers.map(verify, manifest["order"][1:-1]))
    verify(manifest["order"][-1])
    verify("PrimeCover1000566")


if __name__ == "__main__":
    main()
