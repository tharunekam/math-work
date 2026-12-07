"""Search all assigned 476-site profiles and keep exact integer certificates."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from hashlib import sha256
from importlib import util
from pathlib import Path
import argparse
import json
import os
import time

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("previous_weight_proposer", HERE.parent / "finite151/search.py")
previous = util.module_from_spec(spec)
spec.loader.exec_module(previous)
PRIMES = previous.primes_to(157)
WIDTH = 476


def write(path, data):
    raw = (json.dumps(data, separators=(",", ":")) + "\n").encode()
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_bytes(raw)
    os.replace(temporary, path)
    return sha256(raw).hexdigest()


def solve(label, output, deadline):
    profile = [0, *map(int, label.split("-"))]
    file = output / (label + ".json")
    partial = output / (label + ".partial.json")
    seed = HERE / "certificates" / file.name
    if file.exists() or seed.exists():
        raw = (file if file.exists() else seed).read_bytes()
        file.write_bytes(raw)
        return {"label": label, "complete": True, "sha256": sha256(raw).hexdigest()}
    work = json.loads(partial.read_bytes()) if partial.exists() else {}
    if not work:
        branch_seed = HERE / "partial" / (label + ".json")
        if branch_seed.exists():
            work.update(json.loads(branch_seed.read_bytes()))
    last_save = time.monotonic()
    def visit(sites, choices):
        nonlocal last_save
        key = "/".join(str(v) for v in choices)
        if work.get(key) is not None:
            return work[key]
        if time.monotonic() >= deadline:
            return None
        if time.monotonic() - last_save > 90:
            write(partial, work)
            last_save = time.monotonic()
        if not sites:
            raise ValueError("Found a putative full residue cover: " + key)
        depth = len(choices)
        if key not in work:
            work[key] = previous.price(sites, PRIMES[depth:])
        if work[key] is not None:
            return work[key]
        if depth >= len(PRIMES):
            raise ValueError("A nonempty terminal set should have a unit certificate")
        p = PRIMES[depth]
        children = []
        for r in range(p):
            child = visit([n for n in sites if n % p != r], [*choices, r])
            if child is None:
                return None
            children.append(child)
        work[key] = {"prime": p, "children": children}
        for r in range(p):
            del work[key + "/" + str(r)]
        return work[key]
    sites = [n for n in range(1, WIDTH + 1)
             if all(n % p != r for p,r in zip(PRIMES, profile))]
    tree = visit(sites, profile)
    if tree is None:
        digest = write(partial, work)
        return {"label": label, "complete": False, "partial_sha256": digest}
    result = {"cutoff": 157, "length": WIDTH, "profile": profile, "tree": tree}
    digest = write(file, result)
    if partial.exists():
        partial.unlink()
    return {"label": label, "complete": True, "sha256": digest}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--shard", required=True, type=int)
    parser.add_argument("--shards", required=True, type=int)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--minutes", type=float, default=300)
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards or args.workers < 1 or args.minutes <= 0:
        raise ValueError("Invalid search budget or partition")
    args.output.mkdir(exist_ok=True, parents=True)
    plan = json.loads((HERE / "plan-eleven.json").read_bytes())
    if plan["cutoff"] != 157 or plan["width"] != WIDTH or len(set(plan["representatives"])) != 156:
        raise ValueError("The 476-site affine census differs")
    selected = plan["representatives"][args.shard::args.shards]
    deadline = time.monotonic() + args.minutes * 60
    ledger = {}
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        active = {pool.submit(solve, label, args.output, deadline): label for label in selected}
        for future in as_completed(active):
            row = future.result()
            label = active[future]
            if row["label"] != label:
                raise ValueError("Wrong source class returned")
            ledger[label] = row
            write(args.output / "search-summary.json", ledger)
            print(json.dumps(row), flush=True)
    complete = {label for label in selected if ledger[label]["complete"]}
    print("CUTOFF157_SEARCH", args.shard, len(complete), len(selected), flush=True)
    return 0 if complete == set(selected) else 1


if __name__ == "__main__":
    raise SystemExit(main())
