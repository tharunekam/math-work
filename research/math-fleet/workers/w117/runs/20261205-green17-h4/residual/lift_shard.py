"""Select only cases left open by a completed disjoint first-pass job."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path

from lift_cases import main as lift
from solve_shard import known


def run(args):
    root = Path(__file__).resolve().parent
    certificates = root / "certificates"
    plan = json.loads((root / "consequences" / "round-two.json").read_bytes())
    first = json.loads((certificates / "solves" / str(plan["first_run"]) / f"shard-{args.shard}.json").read_bytes())
    assert first["shard"] == args.shard and set(first["replayed"]) <= set(first["attempted"])
    existing = known(certificates)
    assert set(first["replayed"]) <= existing
    cases = [k for k in first["attempted"] if k not in existing]
    assert all(k % 8 == args.shard for k in cases)
    args.root, args.facts, args.index = root, root / "consequences", cases
    args.conflicts = plan["conflicts"]
    lift(args)
    saved = []
    comparisons = {}
    for f in sorted(args.out.glob("case-*.json.gz")):
        k = int(f.name.split("-")[1].split(".")[0])
        raw = gzip.decompress(f.read_bytes())
        observed = hashlib.sha256(raw).hexdigest()
        expected = plan["independently_observed"].get(str(k))
        if expected:
            assert observed == expected, (k,observed,expected)
            comparisons[k] = observed
        saved.append(k)
    result = {"preceding_run":plan["first_run"],"source":os.environ.get("GITHUB_SHA"),
              "job":os.environ.get("GITHUB_RUN_ID"),"shard":args.shard,"attempted":cases,
              "replayed":saved,"reproduced_field_hashes":comparisons,"root_proved":False}
    target = args.out/f"shard-{args.shard}.json"
    tmp = target.with_suffix(".tmp")
    tmp.write_text(json.dumps(result,indent=2)+"\n")
    os.replace(tmp,target)
    print(f"shard {args.shard} attempted {len(cases)}, replayed {len(saved)}",flush=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--shard",type=int,required=True)
    p.add_argument("--solver",required=True)
    p.add_argument("--out",type=Path,required=True)
    run(p.parse_args())
