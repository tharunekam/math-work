"""Generate and verify a forest of ordinary Lean refutations, recording exact receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

from compile_leaf import generate


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(tree, node, lean, version, receipts, scratch):
    name = node["id"]
    cnf = tree / f"{name}-core.cnf"
    lrat = tree / f"{name}-core.lrat"
    receipt = receipts / f"{name}.json"
    if receipt.is_file():
        old = json.loads(receipt.read_text())
        if (old["exit_code"] == 0 and old["lean_version"] == version
                and old["cnf_sha256"] == digest(cnf)
                and old["lrat_sha256"] == digest(lrat)
                and old["generator_sha256"] == digest(Path(__file__).with_name("compile_leaf.py"))):
            return
    with tempfile.TemporaryDirectory(dir=scratch, prefix=name+"-") as run:
        proof = Path(run) / "Leaf.lean"
        base_count, learned_count = generate(cnf, lrat, proof)
        command = [str(lean), "-j1", "-s", "131072", "Leaf.lean"]
        start = time.monotonic()
        result = subprocess.run(command, cwd=run, text=True, capture_output=True)
        row = dict(node=name, canonical_case=node["canonical_case"], cnf_sha256=digest(cnf),
                   lrat_sha256=digest(lrat), input_clauses=base_count, learned_clauses=learned_count,
                   generator_sha256=digest(Path(__file__).with_name("compile_leaf.py")),
                   generated_sha256=digest(proof), generated_bytes=proof.stat().st_size,
                   lean_version=version, command=command, elapsed_seconds=round(time.monotonic()-start,3),
                   exit_code=result.returncode, stdout=result.stdout, stderr=result.stderr)
        if result.returncode == 0 and result.stdout.strip() != "'W40Leaf.unsat' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError(row)
        tmp=receipt.with_suffix(".tmp")
        tmp.write_text(json.dumps(row, indent=2)+"\n")
        tmp.replace(receipt)
        print(name, result.returncode, row["elapsed_seconds"], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tree", type=Path)
    p.add_argument("lean", type=Path)
    p.add_argument("receipts", type=Path)
    p.add_argument("--scratch", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--node", action="append", default=[])
    args=p.parse_args()
    lean=args.lean.resolve()
    version=subprocess.check_output([str(lean), "--version"], text=True).strip()
    args.receipts.mkdir(parents=True, exist_ok=True)
    nodes=json.loads((args.tree / "TREE.json").read_text())["nodes"].values()
    nodes=[n for n in nodes if (args.tree/(n["id"]+"-core.lrat")).exists() and
           (not args.node or n["id"] in args.node)]
    nodes.sort(key=lambda n:(args.tree/(n["id"]+"-core.lrat")).stat().st_size)
    # Complete one leaf of each canonical case before working by certificate size.
    first={}
    for node in nodes:
        first.setdefault(node["canonical_case"], node)
    nodes=list(first.values())+[n for n in nodes if n not in first.values()]
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        list(workers.map(lambda n:replay(args.tree,n,lean,version,args.receipts,args.scratch),nodes))
