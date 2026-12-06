"""Replay the adjacent-triple core proof using the pinned native Lean compiler."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PACKET = Path("research/math-fleet/workers/w403/adjacent-moments")
MODULES = [
    ("DyadicDecoder", "DyadicDecoder.lean", []),
    ("ExactNextWeight", "consecutive-triples/ExactNextWeight.lean", ["DyadicDecoder"]),
    ("PrefixTransfer", "isolated-pairs/PrefixTransfer.lean", ["ExactNextWeight"]),
    ("AffineSpacing", "isolated-pairs/AffineSpacing.lean", ["PrefixTransfer"]),
    ("NoHighMark", "isolated-pairs/NoHighMark.lean", ["AffineSpacing"]),
    ("UniversalSpacing", "isolated-pairs/UniversalSpacing.lean", ["NoHighMark"]),
    ("MovingMark", "isolated-pairs/MovingMark.lean", ["UniversalSpacing"]),
    ("ForcedMaskArithmetic", "isolated-pairs/ForcedMaskArithmetic.lean", []),
    ("HighMask", "isolated-pairs/HighMask.lean", ["MovingMark", "ForcedMaskArithmetic"]),
    ("HighProduct", "isolated-pairs/HighProduct.lean", ["HighMask"]),
    ("HighBase", "isolated-pairs/HighBase.lean", ["HighProduct"]),
    ("HighGrowth", "isolated-pairs/HighGrowth.lean", ["HighBase"]),
    ("HighNine", "adjacent-pair-high-word/HighNine.lean", ["HighGrowth"]),
    ("AdjacentPairPrefix", "adjacent-pair-high-word/AdjacentPairPrefix.lean", ["HighGrowth"]),
    ("AdjacentHighBounds", "adjacent-pair-high-word/AdjacentHighBounds.lean",
     ["HighNine", "AdjacentPairPrefix"]),
]
NEW_MODULES = {"HighNine", "AdjacentPairPrefix", "AdjacentHighBounds"}
REQUIRED_THEOREMS = {
    "AdjacentMoments.high_word_offset_nine",
    "AdjacentMoments.offset_nine_count_sum",
    "AdjacentMoments.adjacent_pair_three_forced",
    "AdjacentMoments.adjacent_pair_skip_to_high",
    "AdjacentMoments.adjacent_pair_forced_high_word",
    "AdjacentMoments.adjacent_pair_forced_leading",
    "AdjacentMoments.adjacentPairTarget_upper",
    "AdjacentMoments.adjacent_pair_quadratic_bound",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def hashes(data: bytes) -> dict:
    header = ("blob " + str(len(data)) + "\0").encode("ascii")
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(header + data).hexdigest(),
    }


def run(current: Path, prior: Path, compiler: Path, build: Path) -> int:
    build.mkdir(parents=True, exist_ok=True)
    current = current.resolve()
    prior = prior.resolve()
    compiler = compiler.resolve()
    build = build.resolve()
    manifest_path = current / PACKET / "adjacent-pair-high-word/manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        actual = hashes((current / entry["path"]).read_bytes())
        assert actual["bytes"] == entry["bytes"], entry["path"]
        assert actual["sha256"] == entry["sha256"], entry["path"]
        assert actual["git_blob"] == entry["blob"], entry["path"]
    version = subprocess.run(
        [str(compiler), "--version"], text=True, encoding="utf-8",
        capture_output=True, check=True,
    ).stdout
    assert "4.33.1" in version and "819816b2" in version, version
    (build / "lean-version.txt").write_text(version, encoding="utf-8")
    receipt = {
        "compiler_version": version.strip(),
        "compiler_archive_sha256":
            "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d",
        "worker_commit": subprocess.check_output(
            ["git", "-C", str(current), "rev-parse", "HEAD"], text=True
        ).strip(),
        "dependency_commit": subprocess.check_output(
            ["git", "-C", str(prior), "rev-parse", "HEAD"], text=True
        ).strip(),
        "manifest": hashes(manifest_path.read_bytes()),
        "driver": hashes(Path(__file__).read_bytes()),
        "modules": [],
        "axioms": {},
        "success": False,
    }
    assert receipt["dependency_commit"] == "41e2cad6bc43d0543101fbe41270da1d102c63f0"
    completed = set()
    outputs = []
    for name, relative, dependencies in MODULES:
        source_root = current if name in NEW_MODULES else prior
        source = source_root / PACKET / relative
        data = source.read_bytes()
        destination = build / (name + ".lean")
        destination.write_bytes(data)
        record = {"module": name, "source": str(source), **hashes(data)}
        missing = [dependency for dependency in dependencies if dependency not in completed]
        if missing:
            record.update({"status": "blocked", "missing_dependencies": missing})
            receipt["modules"].append(record)
            print(json.dumps(record), flush=True)
            continue
        command = [str(compiler)]
        if name in NEW_MODULES:
            command.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
        command.extend(["-o", name + ".olean", name + ".lean"])
        environment = dict(os.environ, LEAN_PATH=str(build))
        record["command"] = command
        try:
            process = subprocess.run(
                command, cwd=build, env=environment, text=True, encoding="utf-8",
                capture_output=True, timeout=360,
            )
            output = process.stdout + process.stderr
            record["returncode"] = process.returncode
            record["status"] = "passed" if process.returncode == 0 else "failed"
        except subprocess.TimeoutExpired as error:
            output = str(error)
            record.update({"status": "timeout", "returncode": None})
        (build / (name + ".log")).write_text(output, encoding="utf-8")
        (build / (name + ".command.json")).write_text(
            json.dumps(command, indent=2) + "\n", encoding="utf-8"
        )
        record["output"] = hashes(output.encode("utf-8"))
        receipt["modules"].append(record)
        outputs.append(output)
        print(name + " " + record["status"], flush=True)
        print(output, flush=True)
        if record["status"] == "passed":
            completed.add(name)

    for name, body in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", "\n".join(outputs)
    ):
        axioms = {value.strip() for value in body.split(",") if value.strip()}
        assert axioms <= ALLOWED_AXIOMS, (name, axioms)
        receipt["axioms"][name] = sorted(axioms)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", "\n".join(outputs)):
        receipt["axioms"][name] = []
    missing_theorems = sorted(REQUIRED_THEOREMS - receipt["axioms"].keys())
    receipt["missing_required_axiom_prints"] = missing_theorems
    receipt["success"] = len(completed) == len(MODULES) and not missing_theorems
    (build / "receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(receipt, indent=2), flush=True)
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit("Provide current checkout, prior checkout, native compiler, build directory")
    raise SystemExit(run(*(Path(value) for value in sys.argv[1:])))
