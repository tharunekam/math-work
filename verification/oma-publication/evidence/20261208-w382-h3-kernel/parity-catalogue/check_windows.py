"""Compile the five independent Erdős 142 parity catalogues with the released kernel."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "core-replay"
PROOFS = HERE.parent / "proofs"
RESULT = Path("w382-parity-results").resolve()
WORK = Path(os.environ["RUNNER_TEMP"]) / "w382-parity-catalogue"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_BLOB = "07c5935e169cca5dbe994d8e5c85572ad06a3275"
SOURCE_SHA = "bb2e5ac17462f14dc896a1132c63865d6ada9cc4bd210afbe15d33ea0721ce8a"
ARCHIVES = [
    ("h3-width29-verified-sources.tar.gz", "3efa1b12071ee3e0b72ab451a00e5593e4fe830b",
     "sources/H3StructuralLeft.lean"),
    ("heaviest-board-and-structure.tar.gz", "30df81989c3fbd997461f81c22bccfb99d3de137",
     "H3ProfileSound.lean"),
]
FAMILIES = ("Even14", "Odd13", "Even13", "Odd12", "Even12")


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(name, value):
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def bind_inputs():
    original, = PROOFS.glob("*.lean")
    raw = original.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA or blob(raw) != SOURCE_BLOB:
        raise ValueError("the registered original H3 candidate differs")
    original_text = raw.decode("utf-8")
    family_blocks = {}
    for line in original_text.splitlines():
        header = re.match(r"private def (even|odd)(12|13|14)Group\d+ : List \(Checked", line)
        if header:
            family = header[1].capitalize() + header[2]
            family_blocks.setdefault(family, [])
        row = re.match(r"\s+checkedBlock (\d+) (\d+) (0x[0-9a-f]+)", line)
        if row:
            family_blocks[family].append(tuple(row.groups()))
    for family in FAMILIES:
        source = (HERE / ("Catalogue" + family + ".lean")).read_text(encoding="utf-8")
        parity = "1" if family.startswith("Odd") else "0"
        rows = re.findall(r"^    words " + parity + r" (\d+) (\d+) (0x[0-9a-f]+)", source, re.M)
        if rows != family_blocks[family]:
            raise ValueError("the original payload triples differ for " + family)
    for name, expected, member in ARCHIVES:
        path = ARCHIVE / name
        if blob(path.read_bytes()) != expected:
            raise ValueError("archive identity mismatch: " + name)
        with tarfile.open(path, "r:gz") as archive:
            (WORK / Path(member).name).write_bytes(archive.extractfile(member).read())
    for path in HERE.glob("*.lean"):
        (WORK / path.name).write_bytes(path.read_bytes())


def check(lean, module, report):
    src = WORK / (module + ".lean")
    raw = src.read_bytes()
    text = raw.decode("utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text):
        raise ValueError("disallowed source token: " + module)
    expected = re.findall(r"^#print axioms (\S+)$", text, re.M)
    command = [str(lean), "-DwarningAsError=true", "-Dpp.width=1000", "-o", module + ".olean", src.name]
    row = {"module": module, "command": command, "source_blob": blob(raw),
           "source_sha256": hashlib.sha256(raw).hexdigest(), "expected": expected}
    report["modules"].append(row)
    started = time.monotonic()
    timeout = 420 if module in {"H3StructuralLeft", "H3ProfileSound", "H3ParityWords"} else 1500
    try:
        result = subprocess.run(command, cwd=WORK, capture_output=True, timeout=timeout,
                                env={**os.environ, "LEAN_PATH": str(WORK)})
        row.update(exit=result.returncode, stdout=result.stdout.decode("utf-8", "replace"),
                   stderr=result.stderr.decode("utf-8", "replace"))
    except subprocess.TimeoutExpired as error:
        row.update(exit=None, timeout_seconds=timeout,
                   stdout=(error.stdout or b"").decode("utf-8", "replace"),
                   stderr=(error.stderr or b"").decode("utf-8", "replace"))
    row["seconds"] = round(time.monotonic() - started, 3)
    save(module + ".json", row)
    print(module, row["exit"], row["seconds"], flush=True)
    print(row["stdout"], row["stderr"], flush=True)
    if row["exit"] != 0 or row["stderr"] or not (WORK / (module + ".olean")).is_file():
        raise ValueError("compiler failed in " + module)
    axioms = {}
    for name in expected:
        match = re.search("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", row["stdout"])
        if not match:
            raise ValueError("missing axiom report for " + name)
        values = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
        if not values <= ALLOWED:
            raise ValueError("unexpected axioms for " + name + ": " + str(values))
        axioms[name] = sorted(values)
    row["axioms"] = axioms
    save(module + ".json", row)


def main():
    RESULT.mkdir()
    WORK.mkdir()
    spec = importlib.util.spec_from_file_location("pinned_lean", sys.argv[1])
    loader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    loader.TEMP.mkdir(parents=True, exist_ok=True)
    report = {"workflow_head": os.environ["GITHUB_SHA"], "candidate_blob": SOURCE_BLOB,
              "source_sha256": SOURCE_SHA, "official_distribution": loader.ASSET,
              "modules": [], "complete": False}
    try:
        bind_inputs()
        lean = loader.toolchain()
        version = subprocess.check_output([str(lean), "--version"], encoding="utf-8").strip()
        report["version"] = version
        if "version 4.33.1" not in version or loader.KERNEL not in version:
            raise ValueError("unexpected kernel " + version)
        for module in ("H3StructuralLeft", "H3ProfileSound", "H3ParityWords"):
            check(lean, module, report)
            save("receipt.json", report)
        failed = []
        for family in FAMILIES:
            try:
                check(lean, "Catalogue" + family, report)
            except ValueError as error:
                failed.append(str(error))
            save("receipt.json", report)
        if failed:
            raise ValueError("\n".join(failed))
        report["complete"] = True
    finally:
        save("receipt.json", report)


if __name__ == "__main__":
    main()
