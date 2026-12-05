"""Compile the exact component certificates with the official native Windows Lean kernel."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time
import urllib.request
import zipfile

SOURCE = Path(__file__).resolve().parents[2] / "kernel"
RESULT = Path("w843-windows-results").resolve()
TEMP = Path(os.environ["RUNNER_TEMP"]) / ("w843-lean-" + os.environ["GITHUB_RUN_ID"])
BUILD = TEMP / "build"
ASSET = {
    "name": "lean-4.33.1-windows.zip",
    "id": 523687460,
    "bytes": 842456015,
    "sha256": "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d",
    "url": "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-windows.zip",
}
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CORE_NAMES = [
    "avoidsOdd_of_check", "bounded_embedding", "bounded_rotated",
    "wheel_residue", "sound", "bounded_interval", "bounded_cut", "bounded_residues",
]
BLOCKED = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def digest(path):
    hasher = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            hasher.update(block)
    return hasher.hexdigest()


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def toolchain():
    archive = TEMP / ASSET["name"]
    for attempt in range(3):
        try:
            with urllib.request.urlopen(ASSET["url"], timeout=120) as response, archive.open("wb") as output:
                shutil.copyfileobj(response, output)
            break
        except (OSError, TimeoutError):
            if attempt == 2:
                raise
            time.sleep(5)
    if archive.stat().st_size != ASSET["bytes"] or digest(archive) != ASSET["sha256"]:
        raise ValueError("official Windows release digest differs")
    distribution = TEMP / "toolchain"
    with zipfile.ZipFile(archive) as package:
        for name in package.namelist():
            relative = Path(name.replace("\\", "/"))
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError("invalid release archive member")
        package.extractall(distribution)
    archive.unlink()
    candidates = list(distribution.glob("*/bin/lean.exe"))
    if len(candidates) != 1:
        raise ValueError("unexpected official toolchain layout")
    return candidates[0].resolve()


def axioms(output, declaration):
    prefix = "'" + declaration + "' "
    lines = [line for line in output.splitlines() if line.startswith(prefix)]
    if len(lines) != 1:
        raise ValueError("missing unique axiom report for " + declaration)
    text = lines[0][len(prefix):]
    if text == "does not depend on any axioms":
        return []
    match = re.fullmatch(r"depends on axioms: \[([^\]]*)\]", text)
    if match is None:
        raise ValueError("invalid axiom report for " + declaration)
    values = [name.strip() for name in match[1].split(",") if name.strip()]
    if set(values) - ALLOWED:
        raise ValueError("unexpected kernel axiom for " + declaration)
    return values


def compile_module(lean, module, declarations, report):
    source = BUILD / (module + ".lean")
    content = source.read_bytes()
    if BLOCKED.search(content.decode("utf-8")):
        raise ValueError("disallowed source token in " + module)
    shutil.copyfile(source, RESULT / "sources" / source.name)
    command = [str(lean), "-DwarningAsError=true", "-o", module + ".olean", source.name]
    begin = time.monotonic()
    row = {
        "source_sha256": sha256(content).hexdigest(),
        "source_git_blob": blob(content),
        "command": command,
        "cwd": str(BUILD),
    }
    report["modules"][module] = row
    try:
        checked = subprocess.run(
            command, cwd=BUILD, env={**os.environ, "LEAN_PATH": str(BUILD)},
            text=True, encoding="utf-8", capture_output=True, timeout=5400,
        )
    except subprocess.TimeoutExpired as error:
        row["seconds"] = round(time.monotonic() - begin, 3)
        row["timeout_seconds"] = 5400
        row["exit"] = None
        for field in ("stdout", "stderr"):
            value = getattr(error, field) or ""
            row[field] = value.decode("utf-8", "replace") if isinstance(value, bytes) else value
        save(RESULT / "kernel.json", report)
        raise
    row.update(
        seconds=round(time.monotonic() - begin, 3),
        exit=checked.returncode, stdout=checked.stdout, stderr=checked.stderr,
    )
    save(RESULT / (module + ".json"), row)
    (RESULT / (module + ".log")).write_text(
        checked.stdout + checked.stderr, encoding="utf-8"
    )
    print(module, "exit", checked.returncode, "seconds", row["seconds"], flush=True)
    print(checked.stdout, end="", flush=True)
    print(checked.stderr, end="", flush=True)
    if checked.returncode != 0 or checked.stderr or not (BUILD / (module + ".olean")).is_file():
        raise ValueError("native Lean compilation failed for " + module)
    if "sorryAx" in checked.stdout:
        raise ValueError("unexpected incomplete proof in " + module)
    row["axioms"] = {name: axioms(checked.stdout, name) for name in declarations}
    row["objects"] = {
        path.name: digest(path) for path in sorted(BUILD.glob(module + ".olean*"))
    }
    save(RESULT / (module + ".json"), row)
    save(RESULT / "kernel.json", report)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    RESULT.mkdir()
    (RESULT / "sources").mkdir()
    BUILD.mkdir(parents=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, encoding="utf-8").strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("worker checkout differs from the workflow head")
    manifest = json.loads((SOURCE / "manifest.json").read_text(encoding="utf-8"))
    for file, expected in [
        ("Component.lean", manifest["core_blob"]), ("export.mjs", manifest["exporter_blob"])
    ]:
        if blob((SOURCE / file).read_bytes()) != expected:
            raise ValueError("immutable source digest differs for " + file)
    report = {
        "worker_commit": head, "platform": platform.platform(),
        "machine": platform.machine(), "official_asset": ASSET, "kernel": KERNEL,
        "complete": False, "modules": {}, "finite_replays": {},
    }
    save(RESULT / "manifest.json", manifest)
    try:
        lean = toolchain()
        version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
        report["lean_version"] = version
        print(version, flush=True)
        if "version 4.33.1" not in version or KERNEL not in version:
            raise ValueError("wrong native Lean version")
        shutil.copyfile(SOURCE / "Component.lean", BUILD / "Component.lean")
        compile_module(
            lean, "Component", ["Fleet687.Component." + name for name in CORE_NAMES], report
        )
        for gap in range(1, 11):
            generated = subprocess.check_output(
                ["node", str(SOURCE / "export.mjs"), str(gap), str(BUILD)], text=True, encoding="utf-8"
            )
            row = json.loads(generated)
            expected = next(item for item in manifest["cases"] if item["gap"] == gap)
            if row != expected:
                raise ValueError("independent certificate replay differs")
            report["finite_replays"][str(gap)] = row
            save(RESULT / ("Case" + str(gap) + "-finite.json"), row)
            module = "Case" + str(gap)
            data = (BUILD / (module + ".lean")).read_bytes()
            if len(data) != row["lean_bytes"] or blob(data) != row["lean_blob"]:
                raise ValueError("generated exact Lean differs")
            compile_module(
                lean, module,
                ["Fleet687.Component.Case" + str(gap) + "." + name
                 for name in ("upper_in_normalized_period", "upper", "attainable")],
                report,
            )
        report["complete"] = True
        report["exit"] = 0
    except Exception as error:
        report["error"] = type(error).__name__ + " " + str(error)
        raise
    finally:
        save(RESULT / "kernel.json", report)


if __name__ == "__main__":
    main()
