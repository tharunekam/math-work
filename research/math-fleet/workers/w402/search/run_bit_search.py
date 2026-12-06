"""Replay the bounded packed-neighborhood search and its complete distance-nine theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def checked_source(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError("changed source: " + str(path))
    return raw.decode("utf-8")


def sources(worker, manifest):
    core = checked_source(worker / "paired-nine/PairedCore.lean", manifest["original_core_sha256"])
    nine = checked_source(worker / "packed/PairedNinePacked.lean", manifest["original_packed_nine_sha256"])
    old = """def reversedClosingPath (old : Array (List ℕ)) (layers : Array ℕ)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  (findClosingPath old layers pivot steps neighbor [neighbor]).map List.reverse"""
    new = """def reversedClosingPath (layers : W402.BitParallelReach.Cache)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  W402.BitParallelReach.search layers pivot neighbor steps"""
    if core.count(old) != 1 or not nine.startswith("import PairedCore\n"):
        raise ValueError("unexpected graph source")
    core = "import BitParallelReach\n" + core.replace(old, new)
    first = core.index("def sharedRanklessResidual ")
    end = core.index("private theorem sameBool", first)
    section = core[first:end]
    for before, after, count in (
        ("(layers : Array ℕ)", "(layers : W402.BitParallelReach.Cache)", 1),
        ("reversedClosingPath old layers", "reversedClosingPath layers", 2),
        ("let layers := closingLayers old pivot", "let layers := W402.BitParallelReach.prepare old pivot", 1),
    ):
        if section.count(before) != count:
            raise ValueError("source differs at " + before)
        section = section.replace(before, after)
    return {
        "BitParallelReach": (worker / "lean/BitParallelReach.lean").read_bytes().decode("utf-8"),
        "BitReachSmoke": (worker / "lean/BitReachSmoke.lean").read_bytes().decode("utf-8"),
        "BitReachCore": core[:first] + section + core[end:],
        "BitReachNine": nine.replace("import PairedCore\n", "import BitReachCore\n", 1),
    }


def check(worker, replay, mathlib, lean_bin):
    receipts = replay / "receipts"
    receipts.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/bit-search.json").read_bytes())
    for module, source in sources(worker, manifest).items():
        raw = source.encode("utf-8")
        if manifest["modules"][module] != {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}:
            raise ValueError("generated source differs: " + module)
        (replay / (module + ".lean")).write_bytes(raw)
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = (lean_bin / (name + suffix) for name in ("lean", "lake"))
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(replay)
    version = subprocess.check_output([lean, "--version"], env=env).decode()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unrecognized Lean revision")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib).decode().strip()
    if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("unrecognized Mathlib revision")
    context = {
        "lean_version": version, "mathlib": revision,
        "worker_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worker).decode().strip(),
        "whole_bounded_graph_proof": False,
    }
    write_json(receipts / "bit-search-context.json", context)
    print("W402_BIT_CONTEXT " + json.dumps(context, sort_keys=True), flush=True)

    def compile_module(module, timeout, declarations):
        log = receipts / (module + ".log")
        status = run_command([lean, "-j1", "-o", module + ".olean", module + ".lean"],
                             replay, log, timeout, env)
        result = {**manifest["modules"][module], "module": module, "exit": status, "accepted": False,
                  "command_receipt": json.loads(log.with_suffix(".command.json").read_bytes())}
        if status == 0:
            try:
                content = log.read_bytes().decode("utf-8", errors="replace")
                if re.search(r"(?im)^.*?warning:", content):
                    raise ValueError("kernel emitted a warning")
                result["axioms"] = {declaration: axiom_audit(content, declaration) for declaration in declarations}
                result["olean_sha256"] = hashlib.sha256((replay / (module + ".olean")).read_bytes()).hexdigest()
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        write_json(receipts / (module + ".receipt.json"), result)
        print("W402_BIT_RESULT " + json.dumps(result, sort_keys=True), flush=True)
        return result["accepted"]

    if not compile_module("BitParallelReach", 120, []):
        return 1
    tests = ["W402.BitParallelReach." + name for name in
             ("chosen_first_path", "no_repeated_vertex", "all_adjacency_lanes", "complete_frontier")]
    if not compile_module("BitReachSmoke", 120, tests):
        return 1
    imports = re.findall(r"^import (Mathlib\.\S+)$", (replay / "BitReachCore.lean").read_text(encoding="utf-8"), re.M)
    if not imports:
        raise ValueError("missing expected Mathlib imports")
    cache_env = dict(env)
    cache_env.pop("LEAN_PATH", None)
    status = run_command([lake, "exe", "cache", "get", *imports], mathlib, receipts / "cache.log", 1800, cache_env)
    if status:
        return status
    python = "python" if os.name == "nt" else "python3"
    installed = subprocess.check_output(
        [lake, "env", python, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=mathlib, env=cache_env).decode().strip()
    env["LEAN_PATH"] = str(replay) + os.pathsep + installed
    if not compile_module("BitReachCore", 1800, []):
        return 1
    return 0 if compile_module("BitReachNine", 1200, [manifest["theorem"]]) else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "replay", "mathlib", "lean_bin"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    raise SystemExit(check(args.worker.resolve(), args.replay.resolve(), args.mathlib.resolve(), args.lean_bin.resolve()))
