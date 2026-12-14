#!/usr/bin/env python3
"""Freeze and replay a complete D0 rational packet using the unmodified checker.

This produces no Lean verdict. Partition auditing requires all 172 original
seed regions and both complementary children at every new split.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "generic"))
from common import Recorder, binding, require_binding, utc, write_json

CHECKER_SHA256 = "7886d71fc63f22ffa362ef4e2d4b7b68960c57791c5562d4ed886474143f41ff"
GRAPH_SHA256 = "999f143e0da191a362ced91f11a8b7e061bd3021fb5f05aefcd4da1b455fb9cd"
SEED_SHA256 = "d3afdb10d42d63e2cf24b5387697ef7cf86dfcceb37f1a32577a4c2f4506b1e4"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--certificate", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo = args.repository.resolve()
    inputs = HERE.parents[1] / "inputs"
    original_checker = inputs / "check.py"
    graph = inputs / "verify.py"
    auditor = HERE / "partition.py"
    rec = Recorder(args.output)
    raw = args.certificate.read_bytes()
    frozen = rec.root / "certificate.json"
    frozen.write_bytes(raw)
    result = {
        "session_id": "sess-20261214-0603-1a4f", "status": "running",
        "scope": "Complete rational algebra and exhaustive split coverage; no Lean verdict",
        "lean_checked": False, "registered_stock_verdict": None,
        "started_at_utc": utc(), "certificate": binding(frozen),
        "checker": binding(original_checker), "graph_source": binding(graph),
        "partition_auditor": binding(auditor), "runner": binding(__file__),
    }
    for source, name in [(original_checker, "executed-original-check.py"),
                         (graph, "executed-original-verify.py"),
                         (auditor, "executed-partition.py"),
                         (Path(__file__), "executed-replay.py"),
                         (HERE.parent / "generic/common.py", "executed-common.py")]:
        (rec.root / name).write_bytes(source.read_bytes())
    try:
        assert result["checker"]["sha256"] == CHECKER_SHA256
        assert result["graph_source"]["sha256"] == GRAPH_SHA256
        seed_compressed = (inputs / "alpha-7-18.json.gz").read_bytes()
        seed_raw = gzip.decompress(seed_compressed)
        assert hashlib.sha256(seed_raw).hexdigest() == SEED_SHA256
        (rec.root / "seed.json.gz").write_bytes(seed_compressed)
        result["seed_decoded_sha256"] = SEED_SHA256
        spec = importlib.util.spec_from_file_location("strict_partition", auditor)
        partition = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(partition)
        seed = partition.decode(seed_raw)
        packet = partition.decode(raw)
        accepted, opened, counts = partition.validate_partition(packet, seed, "2/5")
        assert not opened, "final packet contains OPEN leaves"
        assert counts["finished_leaves"] > 0
        assert counts["inherited_branches"] == 171
        structural = {
            "status": "passed", "alpha": "2/5", "orientation": [[8, 9], [8, 11], [8, 12]],
            "seed_regions": 172, "counts": dict(counts), "open_leaves": 0,
            "all_original_regions_preserved": True, "both_split_children_preserved": True,
            "strict_unique_json_keys": True, "no_nonfinite_json_values": True,
            "all_split_coordinates_are_integers": True,
            "all_certificate_rationals_are_strings": True,
            "certificate_sha256": result["certificate"]["sha256"],
        }
        write_json(rec.root / "partition-audit.json", structural)
        result["partition"] = structural
        _, output, _ = rec.run("base-commit", ["git", "rev-parse", "HEAD"], cwd=repo)
        result["base_commit"] = output.decode().strip()
        rec.run("python-version", [sys.executable, "--version"], cwd=rec.root)
        command = [sys.executable, original_checker, "--certificate", frozen,
                   "--mask", "16383", "--heavy", "0,1,2,3,4,5,6,7", "--alpha", "2/5",
                   "--order", "8,9", "--order", "8,11", "--order", "8,12"]
        _, output, stderr = rec.run("unmodified-original-checker", command, cwd=rec.root, timeout=1800)
        report = json.loads(output)
        assert report["sha256"] == result["certificate"]["sha256"]
        assert report["alpha"] == "2/5"
        assert report["vertices"] == list(range(14))
        assert report["heavy"] == list(range(8))
        assert report["order_assumptions"] == [[8, 9], [8, 11], [8, 12]]
        assert len(report["leaves"]) == len(accepted) == counts["finished_leaves"]
        assert not stderr, "checker wrote unexpected stderr"
        write_json(rec.root / "leaf-paths.json", [
            {"path": path, **leaf} for path, leaf in zip(accepted, report["leaves"])])
        require_binding(original_checker, result["checker"])
        require_binding(graph, result["graph_source"])
        require_binding(auditor, result["partition_auditor"])
        require_binding(frozen, result["certificate"])
        result.update(status="passed", unmodified_checker_exit_code=0,
                      rational_leaves=len(accepted), open_leaves=0)
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
