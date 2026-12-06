"""Restore the exact canonical environment and verify W843 recurrences on native Windows."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path.cwd()
EVIDENCE = ROOT / "evidence"
FORMAL = ROOT / "formal"
WORKER = EVIDENCE / "research/math-fleet/workers/w843"
LATE = WORKER / "late-primes"
RESULT = ROOT / "results"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MANIFEST_SHA = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOADER_COMMIT = "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
LOADER_PATH = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def head(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True, encoding="utf-8"
    ).strip()


def checked_command(command, env, name):
    log = RESULT / (name + ".log")
    started = time.monotonic()
    with log.open("w", encoding="utf-8", newline="\n") as stream:
        process = subprocess.run(
            list(map(str, command)), cwd=FORMAL, env=env, text=True, encoding="utf-8",
            stdout=stream, stderr=subprocess.STDOUT,
        )
    print(log.read_text(encoding="utf-8"), end="", flush=True)
    receipt = {
        "command": list(map(str, command)), "cwd": str(FORMAL),
        "seconds": round(time.monotonic() - started, 3),
        "exit": process.returncode, "log_sha256": sha256(log.read_bytes()).hexdigest(),
    }
    save(RESULT / (name + ".json"), receipt)
    print(json.dumps(receipt, sort_keys=True), flush=True)
    if process.returncode:
        raise subprocess.CalledProcessError(process.returncode, command)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    RESULT.mkdir(exist_ok=True)
    family = os.environ.get("W843_CHECK_FAMILY", "recurrences")
    if family not in {"recurrences", "finite", "affine", "polynomial"}:
        raise ValueError("unknown canonical proof family")
    runtime = {
        "family": family,
        "source_commit": os.environ["GITHUB_SHA"], "formal_commit": FORMAL_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT, "kernel": KERNEL,
        "platform": sys.platform, "complete": False,
    }
    try:
        if head(EVIDENCE) != os.environ["GITHUB_SHA"] or head(FORMAL) != FORMAL_COMMIT:
            raise ValueError("source checkout differs")
        if sha256((FORMAL / "lake-manifest.json").read_bytes()).hexdigest() != MANIFEST_SHA:
            raise ValueError("canonical dependency manifest differs")
        if (FORMAL / "lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.33.1":
            raise ValueError("canonical toolchain differs")
        loader_root = ROOT / "native-loader"
        if head(loader_root) != LOADER_COMMIT:
            raise ValueError("native asset loader checkout differs")
        loader = loader_root / LOADER_PATH
        data = loader.read_bytes()
        if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != LOADER_BLOB:
            raise ValueError("native asset loader differs")
        spec = importlib.util.spec_from_file_location("w843_exact_native_asset", loader)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        module.TEMP.mkdir(parents=True)
        lean = module.toolchain()
        lake = lean.parent / "lake.exe"
        env = {**os.environ, "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"]}
        runtime["asset"] = module.ASSET
        version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
        if "version 4.33.1" not in version or KERNEL not in version:
            raise ValueError("native Lean kernel differs")
        runtime["lean"] = version
        print(version, flush=True)
        checked_command([lake, "exe", "cache", "get"], env, "mathlib-cache")
        manifest = json.loads((FORMAL / "lake-manifest.json").read_bytes())
        for package in manifest["packages"]:
            if package["type"] == "git":
                if head(FORMAL / ".lake/packages" / package["name"]) != package["rev"]:
                    raise ValueError("canonical dependency checkout differs")
        if head(FORMAL / ".lake/packages/mathlib") != MATHLIB_COMMIT:
            raise ValueError("canonical Mathlib checkout differs")
        checked_command([lake, "build", "FormalConjectures/ErdosProblems/687.lean"], env, "canonical-import")
        canonical_object = FORMAL / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/687.olean"
        if not canonical_object.is_file():
            raise ValueError("canonical imported object is missing")
        runtime["canonical_olean_sha256"] = sha256(canonical_object.read_bytes()).hexdigest()
        if family == "affine":
            source = WORKER / "affine"
            canonical = ROOT / "canonical"
            if head(canonical) != os.environ["CANONICAL"]:
                raise ValueError("upstream reduction checkout differs")
            for name in ("check-model", "check-budget"):
                checked_command(["node", source / (name + ".mjs")], env, name)
            checked_command([lake, "env", sys.executable, "-X", "utf8", "-I",
                source / "check.py", canonical, source, RESULT], env, "canonical-affine")
            receipt = json.loads((RESULT / "receipt.json").read_bytes())
            contract = json.loads((source / "claim-scope.json").read_bytes())["kernel_contract"]
            if (len(receipt["theorems"]) != contract["theorems"] or len(receipt["modules"]) != contract["modules"]
                    or any(row["exit"] != 0 for row in receipt["modules"])):
                raise ValueError("incomplete affine theorem receipt")
        else:
            if family == "recurrences":
                for script, reference in [
                    ("universal-packets/replay.mjs", "universal-packets/odd-packet.json"),
                    ("universal-packets/centered.mjs", "universal-packets/centered.json"),
                    ("power-packets/replay.mjs", "power-packets/replay.json"),
                ]:
                    replay = subprocess.check_output(["node", str(LATE / script)])
                    if replay != (LATE / reference).read_bytes():
                        raise ValueError("independent integer replay differs for " + script)
                    print("Integer replay matched", script, sha256(replay).hexdigest(), flush=True)
                driver = LATE / "review/windows/proofs.py"
                sources = LATE
            elif family == "polynomial":
                sources = WORKER / "quadratic"
                driver = sources / "windows/polynomial.py"
            else:
                sources = WORKER / "finite-next"
                driver = sources / "review/windows/finite.py"
            checked_command([
                lake, "env", sys.executable, "-X", "utf8", "-I",
                driver, sources, RESULT / "proofs",
            ], env, "canonical-" + family)
            summary = json.loads((RESULT / "proofs/complete.json").read_bytes())
            if summary["complete"] is not True or summary["exit"] != 0:
                raise ValueError("incomplete canonical proof family check")
        runtime["complete"] = True
        runtime["exit"] = 0
    except Exception as error:
        runtime["error"] = type(error).__name__ + " " + str(error)
        raise
    finally:
        save(RESULT / "runtime.json", runtime)


if __name__ == "__main__":
    main()
