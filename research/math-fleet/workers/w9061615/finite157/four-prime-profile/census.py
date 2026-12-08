"""Audit every stock and new obstruction and affine edge covered by the current certificates."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import zlib

from check import A, B, P, pinned, transport, verify


def audit(stock, current):
    plans = pinned(stock / "plan-eleven.json", B)
    four = pinned(stock / "plan-seven.json", A)
    previous = pinned(stock / "progress.json", P)["weighted_certificates"]
    roots = set(plans["representatives"])
    new_paths = {p.name.removesuffix(".json.zlib"): p for p in (current / "certificates").glob("*.json.zlib")}
    if set(previous) & new_paths.keys() or not (set(previous) | new_paths.keys()) <= roots:
        raise ValueError("duplicate or nonrepresentative certificates")
    results = {}
    with TemporaryDirectory() as tmp:
        for label, prior in previous.items():
            src = stock / "certificates" / (label + ".json")
            pinned(src, prior["sha256"])
            compressed = Path(tmp) / (label + ".json.zlib")
            compressed.write_bytes(zlib.compress(src.read_bytes()))
            results[label] = verify(compressed)
    for label, path in new_paths.items():
        results[label] = verify(path)
    raw = set(results)
    moves = [row for row in plans["transports"] if row["source"] in results]
    transferred = 0
    for row in moves:
        if row["target"] in raw:
            raise ValueError("duplicate affine target")
        transferred += transport(row)
        raw.add(row["target"])
    complete = []
    for x in range(3):
        for y in range(5):
            for z in range(7):
                phase = f"{x}-{y}-{z}"
                if all(f"{phase}-{r}" in raw for r in range(11)):
                    complete.append(phase)
    return {"width": plans["width"], "cutoff": plans["cutoff"], "all_normalized_profiles": plans["profiles"],
            "covered_normalized_profiles": len(raw), "new_representatives": len(new_paths),
            "all_representatives": len(roots), "covered_representatives": len(results),
            "direct_affine_transfers": len(moves), "transported_surviving_sites": transferred,
            "inverse_residue_checks": sum(row["checks"] for row in moves),
            "weighted_leaves": sum(r["leaves"] for r in results.values()),
            "least_margin": min(r["least_margin"] for r in results.values()),
            "complete_four_prime_profiles": sorted(complete),
            "total_four_prime_profiles": four["profiles"],
            "source_hashes": {k: v["sha256_uncompressed"] for k,v in sorted(results.items())}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("predecessor", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.predecessor, Path(__file__).resolve().parents[1]), indent=2, sort_keys=True))
