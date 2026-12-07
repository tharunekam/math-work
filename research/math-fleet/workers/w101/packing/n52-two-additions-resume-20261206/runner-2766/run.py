"""Run the next 32 domains with the original W101 native programs and audit."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

D = Path("research/math-fleet/workers/w101/packing/n52-two-additions-resume-20261206")
ARCHIVE = Path("research/math-fleet/workers/w101/packing/n52-two-additions-resume-20261206/original-archives/w101-n52-domains-2638-2669-20261207.zip")
SOURCE_BLOB = "dd1101e35293fb7edb58adc3fa12bab4ae65b0ee"
START, END = 2766, 2798

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def run():
    assert git_blob(ARCHIVE.read_bytes()) == SOURCE_BLOB
    output = Path(os.environ["RUNNER_TEMP"]) / "n52-results"
    output.mkdir(exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix="n52-source-", dir=os.environ["RUNNER_TEMP"]))
    with zipfile.ZipFile(ARCHIVE) as source:
        names = set(source.namelist())
        manifest = {}
        for line in source.read("SHA256SUMS").decode().splitlines():
            digest, name = line.split(maxsplit=1)
            assert name not in manifest and name in names
            assert hashlib.sha256(source.read(name)).hexdigest() == digest, name
            manifest[name] = digest
        assert set(manifest) | {"SHA256SUMS"} == names
        for name in ("base.cpp", "driver.cpp", "replay.cpp", "audit.cpp", "line_control.cpp",
                     "seed.txt", "domains.txt", "verify.py", "replay_run.py", "chunk.py"):
            (root / name).write_bytes(source.read(name))
    prior = json.loads((D / "domains-2734-2765-verified.json").read_text())
    assert prior["cumulative_completed"] == START and prior["cumulative_excluded_frames"] == 5218500
    old = root / "chunk-2734-2765"
    old.mkdir()
    (old / "summary.json").write_text(json.dumps(prior) + "\n")
    # The original launcher edited the baseline bounds 2446..2477. This source
    # archive already contains a specialized audit and verifier for 2638..2669.
    launcher = (root / "chunk.py").read_text()
    for before, after in [("P('/tmp/w101')", "P(" + repr(str(root)) + ")"),
                          ("P('/mnt/data')", "P(" + repr(str(output)) + ")"),
                          ("first<2446 || it->second.first>=2478", "first<2638 || it->second.first>=2670"),
                          ("range(2446,2478)", "range(2638,2670)")]:
        assert launcher.count(before) == 1, before
        launcher = launcher.replace(before, after)
    assert (root / "audit.cpp").read_text().count("first<2638 || it->second.first>=2670") == 1
    assert (root / "verify.py").read_text().count("range(2638,2670)") == 1
    (root / "chunk.py").write_text(launcher)
    version = subprocess.check_output(["g++", "--version"], text=True)
    (output / "compiler.txt").write_text(version)
    commands = []
    for stem in ("driver", "replay", "line_control"):
        command = ["g++", "-O3", "-std=c++17", stem+".cpp", "-o", stem]
        commands.append(command)
        with (root / (stem+".compile.err")).open("wb") as err:
            subprocess.run(command, cwd=root, stderr=err, check=True)
    command = [sys.executable, "chunk.py", str(START)]
    commands.append(command)
    (output / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
    result = subprocess.run(command, cwd=root)
    chunk = root / f"chunk-{START}-{END-1}"
    if result.returncode:
        # Preserve positive witnesses, deferred frames and incomplete native
        # diagnostics for direct reconstruction even if a negative check failed.
        if chunk.is_dir():
            with zipfile.ZipFile(output / "investigate-native-output.zip", "w", zipfile.ZIP_DEFLATED) as target:
                for p in sorted(chunk.rglob("*")):
                    if p.is_file() and p.name not in ("driver","replay","audit","line_control"):
                        target.write(p, p.relative_to(chunk))
        raise SystemExit(result.returncode)
    raw = output / f"w101-n52-domains-{START}-{END-1}-20261207.zip"
    data = raw.read_bytes()
    with zipfile.ZipFile(raw) as records:
        sums = records.read("SHA256SUMS").decode().splitlines()
        assert len(sums) == len(records.namelist())-1
        for line in sums:
            digest, name = line.split(maxsplit=1)
            assert hashlib.sha256(records.read(name)).hexdigest() == digest, name
        summary = json.loads(records.read("summary.json"))
        assert summary["completed_domains"] == list(range(START, END))
        assert summary["cumulative_completed"] == END and summary["pending_replays"] == []
        assert summary["excluded_frames"] == summary["initial_counts"]["tried"]
        assert summary["cumulative_excluded_frames"] == prior["cumulative_excluded_frames"] + summary["excluded_frames"]
        assert records.read("line_control.log").decode().strip() == "matched=1000 true=504 false=496"
        assert summary["control_cells"] == 256
    receipt = dict(summary, interval=[START, END-1], archive=raw.name,
                   sha256=hashlib.sha256(data).hexdigest(), git_blob_sha1=git_blob(data),
                   bytes=len(data), manifest_entries=len(sums), compiler=version.splitlines()[0],
                   source_commit=os.environ["GITHUB_SHA"], native_run=os.environ["GITHUB_RUN_ID"],
                   compiler_commands=commands, exit=0, scope="N52 side-198 original boundary-frame inventory only")
    (output / f"domains-{START}-{END-1}-verified.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt), flush=True)

if __name__ == "__main__":
    run()
