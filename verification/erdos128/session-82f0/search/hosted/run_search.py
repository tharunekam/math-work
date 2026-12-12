#!/usr/bin/env python3
"""Run a frozen, bounded numerical search and validate only complete exact packets."""
import argparse
from fractions import Fraction
import importlib
import importlib.metadata
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from process import Recorder, binding, require_binding, utc, write_json

HERE = Path(__file__).resolve().parent
PREFIX = "verification/erdos128/session-82f0/"


def complete_tree(node):
    if not isinstance(node, list) or not node:
        return False
    if node[0] == "b":
        return len(node) == 5 and complete_tree(node[3]) and complete_tree(node[4])
    if node[0] == "r":
        return len(node) == 2 and isinstance(node[1], list) and len(node[1]) == 2
    if node[0] == "q":
        return len(node) == 2 and isinstance(node[1], list) and len(node[1]) == 3
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--request", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    repo, request_path = Path(args.repository).resolve(), Path(args.request).resolve()
    request = json.loads(request_path.read_bytes())
    rec = Recorder(args.output)
    stage, records = rec.root / "source", rec.root / "search-records"
    stage.mkdir()
    records.mkdir()
    result = {"schema_version": 1, "scope": "Numerical certificate search; no Lean acceptance",
              "status": "running", "started_at_utc": utc(), "request": binding(request_path),
              "github_run": os.environ.get("GITHUB_RUN_ID"), "github_sha": os.environ.get("GITHUB_SHA"),
              "registered_stock_verdict": None, "lean_verdict": None, "validator_outcomes": []}
    (rec.root / "request.json").write_bytes(request_path.read_bytes())
    try:
        if request.get("schema_version") != 1 or request.get("kind") != "E128_BOUNDED_Q_SEARCH":
            raise ValueError("Wrong search request schema")
        if not re.fullmatch("[0-9a-f]{40}", request["source_commit"]):
            raise ValueError("Source commit is not immutable")
        if (request["alpha"], request["mask"], request["heavy"]) != (
                "2/5", 24574, [1, 2, 3, 4, 5, 6, 7, 9]):
            raise ValueError("Changed donor domain")
        if (request["node_limit"], request["time_limit_seconds"], request["split_mode"]) != (
                2000, 2700, "dual-capacity"):
            raise ValueError("Changed approved search budget")
        if request["max_depth"] != 64:
            raise ValueError("Changed approved depth budget")
        thread_limits = {"OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
        if request.get("thread_limits") != thread_limits:
            raise ValueError("Changed approved numerical thread limits")
        os.environ.update(thread_limits)
        frozen = {x["path"] for x in request["files"]}
        if len(frozen) != len(request["files"]):
            raise ValueError("Duplicate frozen source paths")
        if request["entrypoint"] != PREFIX + "search/recursive_sos.py" or request["entrypoint"] not in frozen:
            raise ValueError("Entrypoint is not the approved frozen search")
        if sys.version_info[:2] != (3, 12):
            raise ValueError("Search requires Python 3.12.x")
        packages = {name: importlib.metadata.version(name)
                    for name in ("numpy", "scipy", "sympy", "mpmath")}
        if packages != request["packages"]:
            raise ValueError("Numerical package revision mismatch")
        highs = importlib.import_module("scipy.optimize._highspy._core")
        if not hasattr(highs, "_Highs"):
            raise ValueError("Pinned private HiGHS interface absent")
        result["versions"] = {"python": sys.version, "packages": packages,
                              "private_highs_module": str(highs.__file__),
                              "private_highs_binary": binding(highs.__file__)}
        rec.run("pip-freeze", [sys.executable, "-m", "pip", "freeze", "--all"],
                cwd=stage, timeout=60)
        _, head, _ = rec.run("host-commit", ["git", "rev-parse", "HEAD"], cwd=repo, timeout=60)
        result["host_commit"] = head.decode().strip()
        result["source_commit"] = request["source_commit"]
        for index, entry in enumerate(request["files"]):
            path = entry["path"]
            if not path.startswith(PREFIX) or Path(path).is_absolute() or ".." in Path(path).parts:
                raise ValueError("Escaping frozen source path")
            _, raw, _ = rec.run(f"input-{index:02d}",
                               ["git", "show", request["source_commit"] + ":" + path],
                               cwd=repo, timeout=60)
            dest = stage / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            require_binding(dest, entry)
        packet = records / "alpha-2-5.json"
        command = [sys.executable, "-u", str(stage / request["entrypoint"]),
                   "--mask", "24574", "--heavy", "1,2,3,4,5,6,7,9", "--alpha", "2/5",
                   "--node-limit", "2000", "--output", str(packet)]
        env = dict(os.environ)
        env.pop("E128_RESUME", None)
        env.update(E128_SPLIT_MODE="dual-capacity", E128_MAX_DEPTH="64",
                   PYTHONUNBUFFERED="1", PYTHONDONTWRITEBYTECODE="1")
        env.update(thread_limits)
        result["search_environment"] = {x: env[x] for x in (
            "E128_SPLIT_MODE", "E128_MAX_DEPTH", "PYTHONUNBUFFERED", "PYTHONDONTWRITEBYTECODE",
            "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS")}
        search, _, _ = rec.run("bounded-search", command, cwd=stage, env=env,
                               timeout=2700, required=False)
        result["search_command"] = search
        result["status"] = "search_incomplete"
        result["interpretation"] = "No full certificate; retained partial records are not a counterexample."
        full = False
        if packet.is_file():
            try:
                candidate = json.loads(packet.read_bytes())
                full = (candidate.get("alpha") == "2/5" and candidate.get("orientation") == []
                        and complete_tree(candidate.get("tree")))
            except (ValueError, RecursionError):
                full = False
        result["structurally_complete_packet"] = full
        if full:
            result["certificate"] = binding(packet)
            if len(request["validators"]) != 2:
                raise ValueError("Exactly two named q validators are required")
            for index, validator in enumerate(request["validators"]):
                if validator["path"] not in frozen:
                    raise ValueError("Validator source is not frozen")
                arguments = [str(packet) if x == "{packet}" else x for x in validator["arguments"]]
                record, _, _ = rec.run("q-validator-" + str(index + 1),
                    [sys.executable, "-u", str(stage / validator["path"]), *arguments],
                    cwd=stage / Path(validator["path"]).parent, env=env, timeout=300, required=False)
                result["validator_outcomes"].append({"name": validator["name"],
                    "exit_code": record["exit_code"], "timed_out": record.get("timed_out", False)})
            valid = all(x["exit_code"] == 0 and not x["timed_out"]
                        for x in result["validator_outcomes"])
            result["status"] = "complete_exact_certificate" if valid else "full_candidate_rejected"
            result["interpretation"] = ("Both exact rational checks passed; no Lean result."
                                        if valid else "A full candidate failed an exact check; no math conclusion.")
    except Exception as exc:
        result.update(status="harness_failure", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        result["record_files"] = [
            {"path": str(p.relative_to(rec.root)), **binding(p)}
            for p in sorted(records.rglob("*")) if p.is_file()
        ]
        write_json(rec.root / "result.json", result)
        rec.index()
    print(json.dumps({"status": result["status"],
                      "structurally_complete_packet": result.get("structurally_complete_packet", False),
                      "validator_outcomes": result["validator_outcomes"]}), flush=True)
    return 1 if result["status"] in ("harness_failure", "full_candidate_rejected") else 0


if __name__ == "__main__":
    sys.exit(main())
