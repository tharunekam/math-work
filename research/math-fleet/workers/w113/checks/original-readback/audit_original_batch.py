"""Replay newly returned official verdict ZIPs against each unique original source archive once."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from audit_one_original import transient_repository
from checkpoint_originals import stage
import read_official_lanes as early
from read_original_progress import collect
import read_replacement_lanes as regional


def verify_batch(artifacts, repository, cache, output):
    metadata = defaultdict(list)
    expected = {}
    regions = set()
    for art in artifacts:
        aid = art["id"]
        name = art["name"]
        run = art["workflow_run"]["id"]
        if run == early.RUN and name.startswith("w113-early-c00-lane-"):
            region = 0
        elif run == regional.RUN and name.startswith("w113-physical-c8-lane"):
            region = 8
        else:
            raise ValueError("unexpected official producer or region")
        if aid in expected:
            raise ValueError("duplicate original artifact")
        expected[aid] = art
        metadata[run].append(art)
        regions.add(region)
    checked = collect(repository, cache, sorted(regions), metadata)
    got = {r["artifact"]["id"] for r in checked["receipts"]}
    if got != set(expected):
        raise ValueError("original receipt set differs from registration")
    output.mkdir(parents=True, exist_ok=True)
    stage(checked, cache, output, seen=set())
    rows = []
    for row in checked["receipts"]:
        aid = row["artifact"]["id"]
        accepted = [d for d in row["decisions"] if d["decision"] == "accepted"]
        rows.append({
            "id": aid, "region": row["region"], "lane": row["lane"], "accepted": len(accepted),
            "proofs": sum(d["path"].startswith("proofs/") for d in accepted),
            "reductions": sum(d["path"].startswith("reductions/") for d in accepted),
            "issues": [d for d in row["decisions"] if d["decision"] != "accepted"],
            "digest": expected[aid]["digest"],
        })
    return rows

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["metadata","coordinator","reader","cache","output"]:
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    repo=transient_repository(args.coordinator,args.reader)
    print(json.dumps(verify_batch(json.loads(args.metadata.read_bytes()),repo,args.cache,args.output)))
