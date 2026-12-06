"""Check the archived certificate parts with the pinned ordinary Lean kernel."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[6]
KERNEL_SOURCES = HERE.parent / "kernel"
RESULT = Path("sliced-results").resolve()
BUILD = Path(os.environ["RUNNER_TEMP"]) / ("w843-sliced-" + os.environ["GITHUB_RUN_ID"] + "-" + sys.argv[1])
LOADER = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BLOCKED = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
CORE_NAMES = [
    "avoidsOdd_of_check", "bounded_embedding", "bounded_rotated",
    "wheel_residue", "sound", "bounded_interval", "bounded_cut", "bounded_residues",
]


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(name, value):
    (RESULT / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compile_module(lean, loader, module, declarations, report):
    source = BUILD / (module + ".lean")
    content = source.read_bytes()
    if BLOCKED.search(content.decode("utf-8")):
        raise ValueError("disallowed source token in " + module)
    shutil.copyfile(source, RESULT / "sources" / source.name)
    command = [str(lean), "-DwarningAsError=true", "-o", module + ".olean", source.name]
    row = {"command": command, "cwd": str(BUILD), "source_sha256": sha256(content).hexdigest(),
           "source_git_blob": blob(content), "timeout_seconds": 1800}
    report["modules"][module] = row
    start = time.monotonic()
    try:
        process = subprocess.run(
            command, cwd=BUILD, env={**os.environ, "LEAN_PATH": str(BUILD)},
            text=True, encoding="utf-8", capture_output=True, timeout=1800,
        )
    except subprocess.TimeoutExpired as error:
        row.update(exit=None, seconds=round(time.monotonic()-start, 3), timeout=True)
        for field in ("stdout", "stderr"):
            value = getattr(error, field) or ""
            row[field] = value.decode("utf-8", "replace") if isinstance(value, bytes) else value
        save(module + ".json", row)
        save("kernel.json", report)
        raise
    row.update(exit=process.returncode, seconds=round(time.monotonic()-start, 3),
               stdout=process.stdout, stderr=process.stderr)
    save(module + ".json", row)
    (RESULT / (module + ".log")).write_text(process.stdout + process.stderr, encoding="utf-8")
    print(module, "exit", row["exit"], "seconds", row["seconds"], flush=True)
    print(process.stdout, end="", flush=True)
    print(process.stderr, end="", flush=True)
    if process.returncode != 0 or process.stderr or not (BUILD / (module + ".olean")).is_file():
        raise ValueError("ordinary kernel compilation failed for " + module)
    if "sorryAx" in process.stdout:
        raise ValueError("incomplete proof in " + module)
    row["axioms"] = {name: loader.axioms(process.stdout, name) for name in declarations}
    row["objects"] = {}
    for path in sorted(BUILD.glob(module + ".olean*")):
        row["objects"][path.name] = digest(path)
        shutil.copyfile(path, RESULT / "objects" / path.name)
    save(module + ".json", row)
    save("kernel.json", report)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    gap = int(sys.argv[1])
    if gap not in (8, 9, 10) or len(sys.argv) != 2:
        raise ValueError("expected case 8, 9 or 10")
    RESULT.mkdir()
    (RESULT / "sources").mkdir()
    (RESULT / "objects").mkdir()
    BUILD.mkdir(parents=True)
    head = subprocess.check_output(["git", "-C", str(EVIDENCE), "rev-parse", "HEAD"],
                                   text=True, encoding="utf-8").strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("checkout differs from workflow source")
    if blob(LOADER.read_bytes()) != LOADER_BLOB:
        raise ValueError("pinned native loader differs")
    spec = importlib.util.spec_from_file_location("w843_native_loader", LOADER)
    loader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    manifest_bytes = (HERE / "generated" / "manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    if blob((KERNEL_SOURCES / "Component.lean").read_bytes()) != manifest["core_blob"]:
        raise ValueError("accepted core source differs")
    regeneration = BUILD / "reproduced"
    replay = subprocess.run(
        ["node", "--max-old-space-size=256", str(HERE / "generate.mjs"), str(KERNEL_SOURCES), str(regeneration)],
        text=True, encoding="utf-8", capture_output=True, check=True,
    )
    (RESULT / "generation.log").write_text(replay.stdout + replay.stderr, encoding="utf-8")
    if (regeneration / "manifest.json").read_bytes() != manifest_bytes:
        raise ValueError("fresh certificate partition differs")
    for case in manifest["cases"]:
        for item in case["files"]:
            stored = HERE / "generated" / ("case" + str(case["gap"])) / item["name"]
            regenerated = regeneration / ("case" + str(case["gap"])) / item["name"]
            data = stored.read_bytes()
            if regenerated.read_bytes() != data or len(data) != item["bytes"] or \
                    sha256(data).hexdigest() != item["sha256"] or blob(data) != item["git_blob"]:
                raise ValueError("exact generated source differs for " + item["name"])
    save("partition-manifest.json", manifest)
    report = {"worker_commit": head, "gap": gap, "platform": platform.platform(),
              "machine": platform.machine(), "kernel": KERNEL,
              "generator_sha256": digest(HERE / "generate.mjs"),
              "manifest_sha256": sha256(manifest_bytes).hexdigest(),
              "fresh_replay": "byte-identical", "complete": False, "modules": {}}
    try:
        if platform.system() == "Windows":
            loader.TEMP = BUILD.parent / (BUILD.name + "-toolchain")
            loader.TEMP.mkdir()
            lean = loader.toolchain()
            report["official_asset"] = loader.ASSET
        elif platform.system() == "Linux":
            if os.environ.get("ELAN_TOOLCHAIN") != "leanprover/lean4:v4.33.1":
                raise ValueError("Linux toolchain selection differs")
            lean = Path(subprocess.check_output(["elan", "which", "lean"], text=True).strip())
            report["toolchain"] = os.environ["ELAN_TOOLCHAIN"]
        else:
            raise ValueError("unsupported target platform")
        report["compiler_sha256"] = digest(lean)
        version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
        report["lean_version"] = version
        print(version, flush=True)
        if "version 4.33.1" not in version or KERNEL not in version:
            raise ValueError("unexpected official Lean kernel")
        shutil.copyfile(KERNEL_SOURCES / "Component.lean", BUILD / "Component.lean")
        compile_module(lean, loader, "Component", ["Fleet687.Component." + n for n in CORE_NAMES], report)
        for current in (5, gap):
            case = next(row for row in manifest["cases"] if row["gap"] == current)
            for item in case["files"]:
                shutil.copyfile(HERE / "generated" / ("case" + str(current)) / item["name"], BUILD / item["name"])
            compile_module(lean, loader, "Case" + str(current) + "Data", [], report)
            for part in case["parts"]:
                compile_module(lean, loader, part["module"], part["declarations"], report)
            compile_module(lean, loader, "Case" + str(current),
                           ["Fleet687.Component.Case" + str(current) + "." + name
                            for name in ("upper_in_normalized_period", "upper", "attainable")], report)
        report["complete"] = True
        report["exit"] = 0
    except Exception as error:
        report["error"] = type(error).__name__ + " " + str(error)
        raise
    finally:
        save("kernel.json", report)


if __name__ == "__main__":
    main()
