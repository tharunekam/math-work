"""Check the immutable W402 generic kernel and distance-nine theorem with pinned Linux Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import urllib.request

SOURCE_COMMIT = "dc215a4e332beaa649013e4d49ca10f51cd01646"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCES = {
    "PairedCore.lean": "4e79b843fcba4e124c8a119e81a60872302dfc210c32306537c839f38f7d4342",
    "PairedNine.lean": "7d26378a9209131278ec88f36f1c1907935db407a0f52f0862e3af5e908a6ffa",
}
BASE = ("https://raw.githubusercontent.com/tharunekam/math-work/" + SOURCE_COMMIT +
        "/research/math-fleet/workers/w402/paired-nine/")


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def command(arguments, directory, environment, output, timeout=1800):
    started = time.monotonic()
    print("RUN " + json.dumps([str(part) for part in arguments]), flush=True)
    with output.open("wb") as log:
        try:
            result = subprocess.run(arguments, cwd=directory, env=environment,
                                    stdout=log, stderr=subprocess.STDOUT,
                                    timeout=timeout, check=False)
            status = result.returncode
        except subprocess.TimeoutExpired:
            status = 124
    record = {
        "arguments": [str(part) for part in arguments],
        "cwd": str(directory),
        "exit": status,
        "seconds": time.monotonic() - started,
        "raw_output_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
    }
    write_json(output.with_suffix(".command.json"), record)
    print(output.read_text(encoding="utf-8", errors="replace"), flush=True)
    print(json.dumps(record, sort_keys=True), flush=True)
    if status:
        raise RuntimeError("command failed with exit " + str(status))


def main(replay, mathlib, lean_bin):
    replay.mkdir(parents=True, exist_ok=True)
    receipts = replay / "receipts"
    receipts.mkdir(exist_ok=True)
    environment = dict(os.environ)
    environment["PATH"] = str(lean_bin) + os.pathsep + environment["PATH"]
    lean = lean_bin / "lean"
    lake = lean_bin / "lake"
    version = subprocess.check_output([lean, "--version"], env=environment).decode()
    if "version 4.33.1," not in version or LEAN_COMMIT not in version:
        raise ValueError("unexpected Lean compiler")
    mathlib_head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if mathlib_head != MATHLIB_COMMIT:
        raise ValueError("unexpected Mathlib revision")
    for name, expected in SOURCES.items():
        with urllib.request.urlopen(BASE + name, timeout=90) as response:
            raw = response.read()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError("changed immutable source " + name)
        (replay / name).write_bytes(raw)
    write_json(receipts / "context.json", {
        "worker_commit": SOURCE_COMMIT,
        "source_sha256": SOURCES,
        "mathlib_commit": mathlib_head,
        "lean_version": version,
        "lean_executable": str(lean),
        "scope": "Native replay of the generic kernel and the distance-nine theorem.",
        "source_reproduction": "Original Windows checks independently reproduced the same seven-file source packet.",
    })
    imports = re.findall(
        r"^import (Mathlib\.\S+)$", (replay / "PairedCore.lean").read_text(), re.M)
    if not imports:
        raise ValueError("missing Mathlib imports")
    command([lake, "exe", "cache", "get", *imports], mathlib, environment,
            receipts / "cache.log")
    lean_path = subprocess.check_output([
        lake, "env", "python3", "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=mathlib, env=environment).decode().strip()
    environment["LEAN_PATH"] = str(replay) + os.pathsep + lean_path
    audit = "\n".join([
        "import PairedCore",
        "#print axioms Erdos64BoundedCycles.indexedAll_get",
        "#print axioms Erdos64BoundedCycles.pairedRow_sound",
        "#print axioms Erdos64BoundedCycles.maskedRow_sound",
        "#print axioms Erdos64BoundedCycles.sparseCopy_sound",
        "",
    ])
    (replay / "PairedAudit.lean").write_text(audit, encoding="utf-8")
    for module in ("PairedCore", "PairedAudit", "PairedNine"):
        command([lean, "-j1", "-o", module + ".olean", module + ".lean"],
                replay, environment, receipts / (module + ".log"))
        write_json(receipts / (module + ".object.json"), {
            "source_sha256": hashlib.sha256((replay / (module + ".lean")).read_bytes()).hexdigest(),
            "olean_sha256": hashlib.sha256((replay / (module + ".olean")).read_bytes()).hexdigest(),
            "exit": 0,
        })
    audit_logs = [(receipts / (module + ".log")).read_text()
                  for module in ("PairedAudit", "PairedNine")]
    audited = []
    for log in audit_logs:
        for match in re.finditer(r"depends on axioms:\s*\[([^]]*)\]", log, re.S):
            axioms = {word.strip() for word in match.group(1).split(",") if word.strip()}
            if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("unexpected axiom dependency")
            audited.append(sorted(axioms))
    if len(audited) != 5:
        raise ValueError("incomplete axiom audit")
    write_json(receipts / "accepted.json", {
        "worker_commit": SOURCE_COMMIT,
        "source_sha256": SOURCES,
        "axiom_audits": audited,
        "exit": 0,
    })
    print("W402_NATIVE_DISTANCE_NINE_ACCEPTED", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("replay", type=Path)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("lean_bin", type=Path)
    args = parser.parse_args()
    main(args.replay.resolve(), args.mathlib.resolve(), args.lean_bin.resolve())
