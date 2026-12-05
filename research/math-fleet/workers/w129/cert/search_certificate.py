"""Find a positive-hint LRAT proof and return it to registered point order."""
import argparse
from hashlib import sha256
from pathlib import Path
import random
import subprocess
from geometric_cnf import instance
from replay import replay


def rename(literal, permutation):
    value = permutation[abs(literal) - 1]
    return value if literal > 0 else -value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int)
    parser.add_argument("outdir", type=Path)
    parser.add_argument("--solver", required=True, type=Path)
    parser.add_argument("--checker", required=True, type=Path)
    args = parser.parse_args()
    directory = args.outdir
    directory.mkdir(exist_ok=True, parents=True)
    variables, rows = instance()
    permutation = list(range(1, len(variables) + 1))
    random.Random(args.seed).shuffle(permutation)
    inverse = [0] * len(variables)
    for original, mapped in enumerate(permutation, 1):
        inverse[mapped - 1] = original
    original = directory / "original.cnf"
    mapped = directory / "mapped.cnf"
    with original.open("w") as first, mapped.open("w") as second:
        for target in (first, second):
            print("p cnf", len(variables), len(rows), file=target)
        for _, clause in rows:
            print(*clause, 0, file=first)
            print(*(rename(v, permutation) for v in clause), 0, file=second)

    raw = directory / "mapped.lrat"
    solver_cmd = [str(args.solver), "--plain", "--stabilizeonly", "--no-chrono",
                  "--lrat", "--no-binary", str(mapped), str(raw)]
    with (directory / "solver.log").open("w") as log:
        run = subprocess.run(solver_cmd, stdout=log, stderr=subprocess.STDOUT)
    if run.returncode != 20:
        raise RuntimeError(f"Solver exit {run.returncode}, expected UNSAT (20)")
    translated = directory / "original.lrat"
    with raw.open() as src, translated.open("w") as dst:
        for line in src:
            words = line.split()
            if words[1] == "d":
                continue
            values = list(map(int, words))
            mid = values.index(0, 1)
            hints = values[mid + 1:-1]
            if not hints or any(h <= 0 for h in hints):
                raise ValueError("expected positive RUP hints")
            print(values[0], *(rename(v, inverse) for v in values[1:mid]), 0, *hints, 0, file=dst)
    certificate = directory / "checked.lrat"
    replay(original, translated, certificate)
    with (directory / "lrat-check.log").open("w") as log:
        run = subprocess.run([str(args.checker), str(original), str(certificate)], stdout=log, stderr=subprocess.STDOUT)
    if run.returncode or "VERIFIED" not in (directory / "lrat-check.log").read_text():
        raise RuntimeError("independent C LRAT replay failed")
    print(f"seed={args.seed} sha256={sha256(certificate.read_bytes()).hexdigest()} bytes={certificate.stat().st_size}", flush=True)


if __name__ == "__main__":
    main()
