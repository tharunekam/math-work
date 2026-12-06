"""Reproduce the finite transports and run their ordinary pinned Lean kernels."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RESULT = Path("transport-results").resolve()
BUILD = Path(os.environ["RUNNER_TEMP"]) / "w843-seven-139"
LOADER = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"


def main():
    RESULT.mkdir()
    BUILD.mkdir()
    evidence = HERE.parents[4]
    head = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("worker checkout differs")
    expected = json.loads((HERE / "alignment-seven.json").read_bytes())
    raw_model = subprocess.check_output(["node", str(HERE / "plan-seven.mjs")])
    if json.loads(raw_model) != expected:
        raise ValueError("affine plan replay differs")
    (RESULT / "integer.json").write_bytes(raw_model)
    raw = LOADER.read_bytes()
    if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != LOADER_BLOB:
        raise ValueError("native loader differs")
    spec = importlib.util.spec_from_file_location("official_native", LOADER)
    loader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    loader.TEMP.mkdir()
    lean = loader.toolchain()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.33.1" not in version or loader.KERNEL not in version:
        raise ValueError("wrong Lean binary")
    meta = {"head": head, "version": version, "release": loader.ASSET,
            "executable_sha256": loader.digest(lean)}
    (RESULT / "environment.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    sources = RESULT / "sources"
    sources.mkdir()
    subprocess.run(["node", str(HERE / "export-seven.mjs"), str(HERE / "alignment-seven.json"),
                    str(HERE / "witness139.json"), str(sources)], check=True)
    for name, digest in json.loads((HERE / "seven-source-sha256.json").read_bytes()).items():
        if sha256((sources / name).read_bytes()).hexdigest() != digest:
            raise ValueError("generated source differs: " + name)
    for name in ["WeightedCover", "Transport"]:
        shutil.copyfile(HERE.parent / "finite-next" / (name + ".lean"), sources / (name + ".lean"))
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    subprocess.run([sys.executable, "-X", "utf8", "-I", str(HERE.parent / "finite-next" / "check.py"),
                    str(sources), str(BUILD / "objects"), str(RESULT), str(sources / "declarations.json")],
                   check=True, env=env)
    if json.loads((RESULT / "success.json").read_bytes()) != {"modules": 14, "exit": 0, "theorems": 92}:
        raise ValueError("unexpected kernel result")


if __name__ == "__main__":
    main()
