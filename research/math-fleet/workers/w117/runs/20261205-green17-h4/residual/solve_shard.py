"""Produce and independently check clausal proofs for signed W02 frontier cases."""
import argparse
import gzip
import json
import os
import subprocess
import tempfile
from pathlib import Path

from residual_rup import OriginalFormula, read_inputs, replay


def read_lrat(clauses, cube, path):
    base = list(clauses) + [(v,) for v in cube]
    boundary = len(base)
    learned = {}
    last = None
    with path.open() as fp:
        for line in fp:
            parts = line.split()
            if not parts or parts[0] == "c" or parts[1] == "d":
                continue
            parts = list(map(int, parts))
            i = parts[0]
            cut = parts.index(0, 1)
            assert i > boundary and i not in learned and parts[-1] == 0
            learned[i] = parts[1:cut], parts[cut+1:-1]
            if cut == 1:
                last = i
                break
    assert last is not None
    needed = {last}
    for i in reversed(learned):
        if i in needed:
            for h in learned[i][1]:
                assert 0 < h < i
                if h > boundary:
                    assert h in learned
                    needed.add(h)
    renumber = {}
    output = []
    for i, (clause, hints) in learned.items():
        if i not in needed:
            continue
        truth = {-v for v in clause}
        used = []
        for h in hints:
            premise = base[h-1] if h <= boundary else learned[h][0]
            if any(v in truth for v in premise):
                continue
            free = [v for v in premise if -v not in truth]
            assert len(free) <= 1
            used.append(h if h <= boundary else renumber[h])
            if not free:
                break
            truth.add(free[0])
        else:
            raise ValueError("LRAT chain has no conflict")
        output.append([clause, used])
        renumber[i] = boundary + len(output)
    replay(clauses, cube, output)
    return output


def known(cert):
    keys = set()
    for path in cert.glob("batch-*-receipt.json"):
        for k in json.loads(path.read_bytes())["checked_ids"]:
            assert k not in keys
            keys.add(k)
    for path in (cert/"solver").glob("case-*.json.gz"):
        k = int(path.name.split("-")[1].split(".")[0])
        assert k not in keys
        keys.add(k)
    return keys


def solve(args):
    root = Path(__file__).resolve().parent
    inputs = root/"inputs"
    database, ledger, left = read_inputs(inputs)
    policy = json.loads((root/"solver_plan.json").read_bytes())
    depth_cases = set(policy["depth12"])
    cdcl_cases = set(policy["cadical1200"])
    todo = left - known(root/"certificates")
    todo = sorted((k for k in todo if k % args.shards == args.shard),
                  key=lambda k: (k not in depth_cases | cdcl_cases, -len(ledger[k]["cube"]), k))
    body = (inputs/"formula.cnf").read_bytes().split(b"\n", 1)[1]
    engine = OriginalFormula(database)
    args.out.mkdir(parents=True, exist_ok=True)
    got = []
    attempts = []
    with tempfile.TemporaryDirectory() as tmp:
        formula, proof = Path(tmp)/"guard.cnf", Path(tmp)/"guard.lrat"
        for k in todo:
            cube = ledger[k]["cube"]
            steps = None
            if k in depth_cases:
                method = "branch12"
                steps, _ = engine.proof(cube, 12, 1500)
                assert steps
            else:
                limit = 1200 if k in cdcl_cases else policy["conflicts"]
                method = f"cadical-plain-{limit}"
                formula.write_bytes(f"p cnf 278 {len(database)+len(cube)}\n".encode()+body+
                                    "".join(f"{v} 0\n" for v in cube).encode())
                pr = subprocess.run([args.solver,"--plain","--lrat","--no-binary","-q","-c",str(limit),
                                     str(formula),str(proof)], capture_output=True, text=True)
                if pr.returncode == 10:
                    (args.out/f"model-{k}.txt").write_text(pr.stdout)
                    raise RuntimeError(f"satisfying model for cube {k}")
                if pr.returncode == 20:
                    steps = read_lrat(database,cube,proof)
                elif pr.returncode != 0:
                    raise RuntimeError((pr.returncode, pr.stderr))
                if k in cdcl_cases:
                    assert steps
            attempts.append(k)
            if steps is None:
                continue
            replay(database,cube,steps)
            row = {"ledger_index":k,"cube":cube,"original_clauses":len(database),"steps":steps}
            path = args.out/f"case-{k:03d}.json.gz"
            data = (json.dumps(row,separators=(",",":"))+"\n").encode()
            tmp_path = path.with_suffix(".tmp")
            tmp_path.write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
            os.replace(tmp_path,path)
            got.append(k)
            print(f"case {k} | {method} | {len(steps)} steps | {len(data)} original bytes",flush=True)
    print(f"shard {args.shard} completed {len(attempts)} attempts, {len(got)} checked contradictions",flush=True)
    (args.out/f"shard-{args.shard}.json").write_text(json.dumps(
        {"source":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_RUN_ID"),"shard":args.shard,
         "attempted":attempts,"replayed":got,"root_proved":False},indent=2)+"\n")


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--solver",required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--shard",type=int,required=True)
    p.add_argument("--shards",type=int,required=True)
    solve(p.parse_args())
