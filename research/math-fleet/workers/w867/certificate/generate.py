"""Regenerate the seed-13 LRAT used for w867, in canonical DIMACS coordinates.

Run from the directory containing geometry.py. Pass the upstream W93 replay.py,
CaDiCaL rel-2.2.0, and drat-trim's lrat-check by path.
"""
import argparse
import gzip
import hashlib
import importlib.util
from pathlib import Path
import random
import subprocess
import tempfile

from geometry import instance

def translate(lit, table):
    code = table[abs(lit)-1]
    return code if lit > 0 else -code

def write_dimacs(path, variables, rows, mapping):
    with path.open("w") as out:
        print("p cnf", len(variables), len(rows), file=out)
        for _, clause in rows:
            print(*(translate(lit, mapping) for lit in clause), 0, file=out)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical", required=True)
    parser.add_argument("--lrat-check", required=True)
    parser.add_argument("--w93-replay", required=True, type=Path)
    parser.add_argument("--output", type=Path, default=Path("case.lrat.gz"))
    args = parser.parse_args()
    replay_digest = hashlib.sha256(args.w93_replay.read_bytes()).hexdigest()
    if replay_digest != "756ed254224fdd70b6ec2bfb5967ce71c94b4779fab5221b53d8e01427c6b4da":
        raise ValueError("W93 replay helper does not match the pinned source")
    spec = importlib.util.spec_from_file_location("w93_replay", args.w93_replay)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    variables, rows = instance()
    identity = list(range(1, len(variables)+1))
    perm = identity.copy()
    random.Random(13).shuffle(perm)
    inverse = [0] * len(perm)
    for i, j in enumerate(perm, 1):
        inverse[j-1] = i
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        original, renamed, raw, restored, checked = (d/f for f in
            ["original.cnf","renamed.cnf","raw.lrat","restored.lrat","checked.lrat"])
        write_dimacs(original, variables, rows, identity)
        write_dimacs(renamed, variables, rows, perm)
        solver = subprocess.run([args.cadical, "--plain", "--stabilizeonly", "--no-chrono",
                                 "--lrat", "--no-binary", str(renamed), str(raw)])
        if solver.returncode != 20:
            raise RuntimeError(f"Expected UNSAT exit 20, saw {solver.returncode}")
        with raw.open() as source, restored.open("w") as dest:
            for line in source:
                fields = line.split()
                if fields[1] == "d":
                    continue
                ns = list(map(int, fields))
                sep = ns.index(0, 1)
                if ns[-1] != 0 or any(h <= 0 for h in ns[sep+1:-1]):
                    raise ValueError("Expected a positive RUP chain")
                print(ns[0], *(translate(i, inverse) for i in ns[1:sep]), *ns[sep:], file=dest)
        mod.replay(original, restored, checked)
        audit = subprocess.run([args.lrat_check,str(original),str(checked)],
                               check=True, text=True, capture_output=True)
        print(audit.stdout, end="")
        if "c VERIFIED" not in audit.stdout.splitlines():
            raise ValueError("Independent checker reported no success")
        args.output.write_bytes(gzip.compress(checked.read_bytes(), compresslevel=9, mtime=0))

if __name__ == "__main__":
    main()
