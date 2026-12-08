"""Compile the exact conditional Erdős 142 rank-22 continuation proofs."""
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
RESULT = Path("w382-core-results").resolve()
WORK = Path(os.environ["RUNNER_TEMP"]) / "w382-rank22-cores"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN_MODULES = ("H2Pattern360", "H2Pattern571", "H2Pattern928")
BANK_ARCHIVE = ("h3-width29-verified-sources.tar.gz", "3efa1b12071ee3e0b72ab451a00e5593e4fe830b")
BITMASK_ARCHIVE = ("FullShelf115-replay.tar.gz", "231441b0bb91df4902502597bcbae5675018d92a")


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(name, value):
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def bind_inputs():
    for bundle, expected, named in ((BANK_ARCHIVE[0], BANK_ARCHIVE[1], None),
                                    (BITMASK_ARCHIVE[0], BITMASK_ARCHIVE[1], "H3BitmaskDual.lean")):
        path = ARCHIVE / bundle
        if blob(path.read_bytes()) != expected:
            raise ValueError("the immutable checked archive differs: " + bundle)
        with tarfile.open(path, "r:gz") as archive:
            for member in archive.getmembers():
                name = Path(member.name).name
                take = name == named if named else (member.name.startswith("sources/")
                        and name.endswith(".lean") and name != "H3StructuralLeft.lean")
                if take and member.isfile():
                    (WORK / name).write_bytes(archive.extractfile(member).read())
    for path in sorted(HERE.glob("*.lean")):
        (WORK / path.name).write_bytes(path.read_bytes())
    modules = {path.stem: path for path in WORK.glob("*.lean")}
    order = []
    pending = set()

    def add(name):
        if name in order:
            return
        if name in pending:
            raise ValueError("cyclic source imports at " + name)
        pending.add(name)
        imports = re.findall(r"^(?:public )?import (?:all )?(\w+)", modules[name].read_text(encoding="utf-8"), re.M)
        for dep in imports:
            if dep in modules:
                add(dep)
        pending.remove(name)
        order.append(name)

    for name in PATTERN_MODULES:
        add(name)
    return order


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
    timeout = 1500 if module.startswith("H2Pattern") else 600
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
    report = {"workflow_head": os.environ["GITHUB_SHA"], "claim": "Three monotone rank-22 cases for Erdős 142", "official_distribution": loader.ASSET,
              "modules": [], "complete": False}
    try:
        order = bind_inputs()
        lean = loader.toolchain()
        version = subprocess.check_output([str(lean), "--version"], encoding="utf-8").strip()
        report["version"] = version
        if "version 4.33.1" not in version or loader.KERNEL not in version:
            raise ValueError("unexpected kernel " + version)
        failed = []
        for module in order:
            try:
                check(lean, module, report)
            except ValueError as error:
                if module not in PATTERN_MODULES:
                    raise
                failed.append(str(error))
            save("receipt.json", report)
        if failed:
            raise ValueError("\n".join(failed))
        report["complete"] = True
    finally:
        save("receipt.json", report)


if __name__ == "__main__":
    main()
