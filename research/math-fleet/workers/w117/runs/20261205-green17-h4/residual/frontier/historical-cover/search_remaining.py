"""Authenticate short original-formula proofs on recorded W02 terminals outside the frozen ledger."""
import argparse
import gzip
import hashlib
import json
import os
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
sys.path.insert(0, str(root))
from residual_rup import OriginalFormula, read_inputs, replay
from verify import read_source


def encode(data):
    return (json.dumps(data, separators=(",", ":")) + "\n").encode()


def main(out, shard, shards, depth):
    assert 0 <= shard < shards and 0 <= depth <= 12
    original, frozen, _ = read_inputs(root / "inputs")
    existing = {tuple(sorted(row["cube"])) for row in frozen}
    source = read_source()
    missing = json.loads((here / "remaining-siblings.json").read_bytes())
    batches = [("siblings", missing), ("external", source["externally_reported_1098"])]
    target = [(kind, i, guard) for kind, guards in batches for i, guard in enumerate(guards)
              if tuple(sorted(guard)) not in existing]
    assert len(target) == 1192
    out.mkdir(exist_ok=True, parents=True)
    oracle = OriginalFormula(original)
    done = []
    for pos, (kind, i, guard) in enumerate(target):
        if pos % shards != shard:
            continue
        name = f"{kind}-{i:04d}.json.gz"
        dest = out / name
        if dest.is_file():
            rec = json.loads(gzip.decompress(dest.read_bytes()))
            assert rec["cube"] == guard and rec["cohort"] == kind and rec["source_index"] == i
            replay(original, guard, rec["steps"])
            done.append({"cohort":kind, "index":i, "steps":len(rec["steps"]), "already_present":True})
            continue
        steps, nodes = oracle.proof(guard, depth, (1 << (depth + 1)) - 1)
        result = {"cohort":kind, "index":i, "steps":None, "nodes":nodes}
        if steps is not None:
            replay(original, guard, steps)
            cert = {"cohort":kind, "source_index":i, "cube":guard,
                    "original_clauses":len(original), "steps":steps}
            raw = encode(cert)
            temp = dest.with_suffix(".partial")
            temp.write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
            os.replace(temp, dest)
            result.update(steps=len(steps), raw_sha256=hashlib.sha256(raw).hexdigest())
        done.append(result)
        if len(done) % 25 == 0:
            print(f"shard {shard}: {len(done)} attempted, {sum(x['steps'] is not None for x in done)} replayed", flush=True)
    summary = {"shard":shard, "shards":shards, "maximum_split_depth":depth,
               "attempted":len(done), "closed":sum(x["steps"] is not None for x in done),
               "disjoint_from_488_frozen_and_53_historical_pending":True,
               "whole_target":False, "records":done}
    (out/f"shard-{shard}.json").write_bytes(encode(summary))
    print(f"shard {shard} completed: {summary['closed']} original-clause refutations", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--shard", type=int, required=True)
    parser.add_argument("--shards", type=int, default=8)
    parser.add_argument("--depth", type=int, default=3)
    args = parser.parse_args()
    main(args.out, args.shard, args.shards, args.depth)
