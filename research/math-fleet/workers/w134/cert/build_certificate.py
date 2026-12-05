"""Reproduce the point-ordered H2 LRAT certificate with CaDiCaL 2.1.2."""
import argparse
import gzip
import hashlib
import pathlib
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from geometric_cnf import instance
from replay import replay

def signed_map(literal, table):
    sign = -1 if literal < 0 else 1
    return sign * table[abs(literal) - 1]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--cadical", default="cadical")
    parser.add_argument("--seed", type=int, default=19)
    parser.add_argument("--cnf", type=pathlib.Path)
    args = parser.parse_args()
    variables, rows = instance()
    permutation = list(range(1, len(variables) + 1))
    random.Random(args.seed).shuffle(permutation)
    inverse = [0] * len(variables)
    for original, renamed in enumerate(permutation, 1):
        inverse[renamed - 1] = original
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        original = work / "original.cnf"
        renamed = work / "renamed.cnf"
        for path, mapping in ((original, list(range(1, len(variables)+1))), (renamed, permutation)):
            with path.open("w") as fp:
                print("p cnf", len(variables), len(rows), file=fp)
                for _, clause in rows:
                    print(*(signed_map(x, mapping) for x in clause), 0, file=fp)
        if args.cnf:
            args.cnf.write_bytes(original.read_bytes())
        raw = work / "raw.lrat"
        proc = subprocess.run([args.cadical, "--plain", "--stabilizeonly", "--no-chrono",
                               "--lrat", "--no-binary", str(renamed), str(raw)])
        if proc.returncode != 20:
            raise RuntimeError(f"CaDiCaL returned {proc.returncode}, expected 20")
        translated = work / "translated.lrat"
        with raw.open() as src, translated.open("w") as dst:
            for line in src:
                words = line.split()
                if words[1] == "d":
                    continue
                values = list(map(int, words))
                mid = values.index(0, 1)
                hints = values[mid+1:-1]
                if any(x <= 0 for x in hints):
                    raise ValueError("Expected positive RUP hints")
                print(values[0], *(signed_map(x, inverse) for x in values[1:mid]),
                      0, *hints, 0, file=dst)
        checked = work / "checked.lrat"
        replay(original, translated, checked)
        proof = checked.read_bytes()
        digest = hashlib.sha256(proof).hexdigest()
        print("Checked LRAT SHA-256", digest)
        args.output.write_bytes(gzip.compress(proof, compresslevel=9, mtime=0))

if __name__ == "__main__":
    main()
