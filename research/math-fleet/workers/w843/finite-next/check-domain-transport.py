"""Reproduce the finite transports and run their ordinary pinned Lean kernels."""
from hashlib import sha1
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RESULT = Path("transport-results").resolve()
BUILD = Path(os.environ["RUNNER_TEMP"]) / "w843-domain-transport"
LOADER = Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()
LOADER_BLOB = "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"


def main():
    RESULT.mkdir()
    BUILD.mkdir()
    evidence = HERE.parents[4]
    head = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("worker checkout differs")
    expected = json.loads((HERE / "alignment-audit.json").read_bytes())
    raw_model = subprocess.check_output(["node", str(HERE / "alignment-audit.mjs")])
    if json.loads(raw_model) != expected:
        raise ValueError("independent finite transport audit differs")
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
    for name in ["WeightedCover", "Transport", "Alignment109"]:
        shutil.copyfile(HERE / (name + ".lean"), sources / (name + ".lean"))
    (sources / "modules.txt").write_text("WeightedCover\nTransport\nAlignment109\n", encoding="utf-8")
    requests = {"WeightedCover": ["Fleet687.Weighted." + name for name in
                ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"]],
                "Transport": ["Fleet687.Weighted.blocked_of_transport"],
                "Alignment109": ["Fleet687.Alignment109.transfer_" + row["source"] + "_" + row["target"]
                                 for row in expected[-1]["translations"]]}
    audit = RESULT / "declarations.json"
    audit.write_text(json.dumps(requests, indent=2), encoding="utf-8")
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    subprocess.run([sys.executable, "-X", "utf8", "-I", str(HERE / "check.py"), str(sources),
                    str(BUILD / "objects"), str(RESULT), str(audit)], check=True, env=env)
    success = json.loads((RESULT / "success.json").read_bytes())
    if success != {"modules": 3, "exit": 0, "theorems": 15}:
        raise ValueError("unexpected kernel result")


if __name__ == "__main__":
    main()
