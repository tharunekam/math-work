"""Reconstruct the accepted H2 numerical join and check the complete geometry on native Windows."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import zipfile

ROOT = Path.cwd()
WORKER = (ROOT / os.environ["WORKER"]).resolve()
RESULT = ROOT / "verified"
MATHLIB = ROOT / "mathlib"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER_COMMIT = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
LOADER_PATH = Path("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
CONCLUSION = {
    "artifact": 15955283568,
    "run": 47548895234,
    "bytes": 111158,
    "sha256": "20a35846e219687fcf2c7244dab9e5be2abe75bc932594caf469222290a9044d",
}
IMPORTS = [
    "Mathlib/Data/Finset/Card.lean", "Mathlib/Data/Fintype/Card.lean",
    "Mathlib/Data/Finset/Sort.lean", "Mathlib/Data/List/Sort.lean",
    "Mathlib/Data/List/Basic.lean",
]


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def git_head(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"],
        text=True, encoding="utf-8",
    ).strip()


def blob(content):
    return sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()


def original_conclusion():
    raw = subprocess.check_output([
        "gh", "api",
        "repos/tharunekam/math-work/actions/artifacts/" + str(CONCLUSION["artifact"]) + "/zip",
    ])
    if len(raw) != CONCLUSION["bytes"] or sha256(raw).hexdigest() != CONCLUSION["sha256"]:
        raise ValueError("original accepted conclusion archive differs")
    archive = RESULT / "original-sliced-conclusion.zip"
    archive.write_bytes(raw)
    target = RESULT / "original-sliced-conclusion"
    with zipfile.ZipFile(archive) as package:
        if package.testzip() is not None:
            raise ValueError("original conclusion ZIP CRC failed")
        for name in package.namelist():
            member = Path(name.replace("\\", "/"))
            if member.is_absolute() or ".." in member.parts:
                raise ValueError("invalid original artifact path")
        package.extractall(target)
    receipt = json.loads((target / "records/SlicedConclusion.json").read_bytes())
    if receipt["exit"] != 0 or receipt["stderr"] or KERNEL not in receipt["lean"]:
        raise ValueError("original conclusion was not cleanly checked")
    if receipt["command"] != [
        "elan", "run", "leanprover/lean4:v4.33.1", "lean",
        "-o", "SlicedConclusion.olean", "SlicedConclusion.lean",
    ]:
        raise ValueError("original checker command differs")
    for name, expected in receipt["objects"].items():
        if Path(name).name != name or sha256((target / name).read_bytes()).hexdigest() != expected:
            raise ValueError("original conclusion object differs")
    print("Original accepted conclusion", json.dumps(receipt, sort_keys=True), flush=True)
    return receipt


def restore_native():
    source = ROOT / "native-loader"
    if git_head(source) != LOADER_COMMIT:
        raise ValueError("native asset-loader checkout differs")
    path = source / LOADER_PATH
    if blob(path.read_bytes()) != LOADER_BLOB:
        raise ValueError("native asset-loader source differs")
    spec = importlib.util.spec_from_file_location("w843_native_lean_asset", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.TEMP.mkdir(parents=True)
    return module.toolchain(), module.ASSET


def command(argv, *, cwd, env, log):
    with log.open("w", encoding="utf-8", newline="\n") as output:
        start = time.monotonic()
        result = subprocess.run(
            list(map(str, argv)), cwd=cwd, env=env, text=True, encoding="utf-8",
            stdout=output, stderr=subprocess.STDOUT,
        )
    print(log.read_text(encoding="utf-8"), end="", flush=True)
    print(log.name, "exit", result.returncode, "seconds",
          round(time.monotonic() - start, 3), flush=True)
    if result.returncode:
        raise subprocess.CalledProcessError(result.returncode, argv)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    RESULT.mkdir(exist_ok=True)
    if git_head(ROOT / "evidence") != os.environ["GITHUB_SHA"]:
        raise ValueError("worker checkout differs")
    if git_head(MATHLIB) != os.environ["MATHLIB"]:
        raise ValueError("pinned Mathlib checkout differs")
    runtime = {
        "worker": os.environ["GITHUB_SHA"], "mathlib": os.environ["MATHLIB"],
        "kernel": KERNEL, "platform": sys.platform, "complete": False,
        "runner_image": os.environ.get("ImageOS"),
        "runner_image_version": os.environ.get("ImageVersion"),
        "source_preparation": "Explicit UTF-8 and LF preserve the original certificate bytes on Windows.",
    }
    try:
        review = subprocess.check_output(["node", str(WORKER / "sharpness/review/optimal-witnesses.mjs")])
        if review != (WORKER / "sharpness/review/optimal-witnesses.json").read_bytes():
            raise ValueError("independent sharp witness replay differs")
        runtime["independent_witness_replay_sha256"] = sha256(review).hexdigest()
        print("Sharp witness replay matched", runtime["independent_witness_replay_sha256"], flush=True)
        runtime["original_conclusion"] = original_conclusion()
        lean, asset = restore_native()
        runtime["official_lean_asset"] = asset
        version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
        runtime["lean_version"] = version
        if "version 4.33.1" not in version or KERNEL not in version:
            raise ValueError("incorrect native Lean kernel")
        print(version, flush=True)
        env = {
            **os.environ,
            "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"],
            "LEAN_BIN": str(lean),
            "W241_NATIVE_LEAN": str(lean),
            "WORKER": str(WORKER),
        }
        lake = lean.parent / "lake.exe"
        command(
            [lake, "exe", "cache", "get", *IMPORTS],
            cwd=MATHLIB, env=env, log=RESULT / "windows-cache.log",
        )
        packages = json.loads((MATHLIB / "lake-manifest.json").read_bytes())
        for package in packages["packages"]:
            if package["type"] == "git":
                if git_head(MATHLIB / ".lake/packages" / package["name"]) != package["rev"]:
                    raise ValueError("Mathlib dependency checkout differs")
        paths = subprocess.check_output(
            [str(lake), "env", sys.executable, "-I", "-c",
             "import os; print(os.environ['LEAN_PATH'])"],
            cwd=MATHLIB, env=env, text=True, encoding="utf-8",
        ).strip()
        env["MATHLIB_PATH"] = os.pathsep.join(
            str((MATHLIB / path).resolve()) for path in paths.split(os.pathsep) if path
        )
        runtime["mathlib_path"] = env["MATHLIB_PATH"]
        command(
            [sys.executable, "-I", WORKER / "sharpness/check_sliced_bounds.py", "SlicedConclusion"],
            cwd=ROOT, env=env, log=RESULT / "windows-numerical-join.log",
        )
        rebuilt = ROOT / "out/records/SlicedConclusion.json"
        shutil.copyfile(rebuilt, ROOT / "build/records/SlicedConclusion.json")
        shutil.copyfile(rebuilt, RESULT / "windows-kernel-join.json")
        shutil.copyfile(ROOT / "out/reconstructed-sources.json", RESULT / "windows-reconstructed-sources.json")
        command(
            [sys.executable, "-I", WORKER / "sharpness/assemble_optimal.py"],
            cwd=ROOT, env=env, log=RESULT / "windows-complete-geometry.log",
        )
        final = json.loads((RESULT / "official.json").read_bytes())
        if final["complete"] is not True or final["exit"] != 0:
            raise ValueError("incomplete geometric assembly")
        runtime["complete"] = True
        runtime["exit"] = 0
    except Exception as error:
        runtime["error"] = type(error).__name__ + " " + str(error)
        raise
    finally:
        save(RESULT / "windows-runtime.json", runtime)


if __name__ == "__main__":
    main()
