"""Generate an H1 certificate and check it against the original clauses.

Adapted from W126 build_h4.py at 34da53878aa86be3587c3017981b317e5e4b0709.
The variable permutation, CLI settings, and positive-RUP conversion follow
W93's cert/build_certificate.py (tharunekam/math-work, 76b66dfd258c8629c4673b3772450c8239c3bfbd).
The dependency trimmer is W93's original cert/replay.py at that revision.
"""
import argparse
import gzip
import hashlib
import importlib.util
from pathlib import Path
import random
import subprocess
import tempfile

from geometric_cnf import instance


def rename(literal, mapping):
    value = mapping[abs(literal) - 1]
    return value if literal > 0 else -value


def write_dimacs(path, variables, rows, mapping):
    with path.open("w") as out:
        print("p cnf", len(variables), len(rows), file=out)
        for _, clause in rows:
            print(*(rename(literal, mapping) for literal in clause), 0, file=out)


def restore_variable_ids(raw, translated, inverse):
    with raw.open() as src, translated.open("w") as dst:
        for line in src:
            fields = line.split()
            if fields[1] == "d":
                continue
            values = list(map(int, fields))
            separator = values.index(0, 1)
            hints = values[separator + 1:-1]
            if values[-1] != 0 or any(h <= 0 for h in hints):
                raise ValueError("Nonpositive or unterminated RUP chain")
            original = (rename(v, inverse) for v in values[1:separator])
            print(values[0], *original, 0, *hints, 0, file=dst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", default=19, type=int)
    parser.add_argument("--cadical", required=True)
    parser.add_argument("--lrat-check", required=True)
    parser.add_argument("--replay", type=Path, required=True)
    args = parser.parse_args()
    if hashlib.sha256(args.replay.read_bytes()).hexdigest() != "756ed254224fdd70b6ec2bfb5967ce71c94b4779fab5221b53d8e01427c6b4da":
        raise ValueError("Unexpected W93 replay.py digest")
    spec = importlib.util.spec_from_file_location("w93_replay", args.replay)
    trimmer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(trimmer)
    variables, rows = instance()
    identity = list(range(1, len(variables) + 1))
    permutation = identity.copy()
    random.Random(args.seed).shuffle(permutation)
    inverse = [0] * len(identity)
    for i, value in enumerate(permutation, 1):
        inverse[value - 1] = i

    with tempfile.TemporaryDirectory(dir=args.output.parent) as temp:
        work = Path(temp)
        original, renamed = work / "original.cnf", work / "renamed.cnf"
        raw, translated, checked = (work / f"{name}.lrat" for name in ("raw", "translated", "checked"))
        write_dimacs(original, variables, rows, identity)
        write_dimacs(renamed, variables, rows, permutation)
        run = subprocess.run([args.cadical, "--plain", "--stabilizeonly", "--no-chrono",
                              "--lrat", "--no-binary", str(renamed), str(raw)])
        if run.returncode != 20:
            raise RuntimeError(f"Expected UNSAT exit 20, got {run.returncode}")
        restore_variable_ids(raw, translated, inverse)
        raw.unlink()
        trimmer.replay(original, translated, checked)
        translated.unlink()
        audited = subprocess.run([args.lrat_check, str(original), str(checked)],
                                 capture_output=True, text=True, check=True)
        print(audited.stdout, end="")
        if "c VERIFIED" not in audited.stdout.splitlines():
            raise RuntimeError("lrat-check did not confirm the final empty clause")
        proof = checked.read_bytes()
        args.output.write_bytes(gzip.compress(proof, compresslevel=9, mtime=0))
        print("seed", args.seed, "clauses", len(rows), "raw_bytes", len(proof),
              "sha256", hashlib.sha256(proof).hexdigest())


if __name__ == "__main__":
    main()
