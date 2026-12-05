"""Generate an H2 certificate and check it against the original clauses.

The variable permutation, CLI settings, and positive-RUP conversion follow
W93's cert/build_certificate.py (tharunekam/math-work, 76b66dfd258c8629c4673b3772450c8239c3bfbd).
The dependency trimmer is W93's original cert/replay.py at that revision.
"""
import argparse
from contextlib import ExitStack
import gzip
import hashlib
import importlib.util
import os
from pathlib import Path
import random
import subprocess
import sys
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


def restore_variable_ids(raw, translated, inverse, input_ids, original_count):
    def original_id(value):
        return input_ids[value - 1] if value <= len(input_ids) else original_count + value - len(input_ids)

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
            print(original_id(values[0]), *original, 0, *(original_id(h) for h in hints), 0, file=dst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", default=19, type=int)
    parser.add_argument("--options", default="--plain,--stabilizeonly,--no-chrono", help="comma-separated CaDiCaL options")
    parser.add_argument("--core", type=Path, help="Use only the original input clauses in a previously verified trace")
    parser.add_argument("--shuffle-inputs", action="store_true")
    parser.add_argument("--cadical", required=True)
    parser.add_argument("--lrat-check", required=True)
    parser.add_argument("--replay", type=Path, required=True)
    parser.add_argument("--ram-trace", action="store_true",
                        help="Hold raw and translated solver traces in Linux anonymous memory files")
    parser.add_argument("--w116-case", type=Path,
                        help="Use the W116 colex pure-color encoder beside this case JSON.")
    args = parser.parse_args()
    if hashlib.sha256(args.replay.read_bytes()).hexdigest() != "756ed254224fdd70b6ec2bfb5967ce71c94b4779fab5221b53d8e01427c6b4da":
        raise ValueError("Unexpected W93 replay.py digest")
    spec = importlib.util.spec_from_file_location("w93_replay", args.replay)
    trimmer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(trimmer)
    if args.w116_case:
        sys.path.insert(0, str(args.w116_case.resolve().parent))
        from case_spec import CaseSpec
        from finite_case import generate
        case = CaseSpec.load(args.w116_case)
        variables = list(range(1, 561))
        rows = [((kind, *points), tuple(clause)) for kind, points, clause in generate(case)]
    else:
        variables, rows = instance()
    identity = list(range(1, len(variables) + 1))
    input_ids = list(range(1, len(rows) + 1))
    if args.core:
        used = set()
        with gzip.open(args.core, "rt") as prior:
            for line in prior:
                numbers = list(map(int, line.split()))
                start = numbers.index(0, 1)
                used.update(h for h in numbers[start + 1:-1] if 1 <= h <= len(rows))
        input_ids = sorted(used)
        if not input_ids:
            raise ValueError("No original clauses in the selected trace")
    if args.shuffle_inputs:
        random.Random(args.seed).shuffle(input_ids)
    print("solver input rows", len(input_ids), flush=True)
    permutation = identity.copy()
    random.Random(args.seed).shuffle(permutation)
    inverse = [0] * len(identity)
    for i, value in enumerate(permutation, 1):
        inverse[value - 1] = i

    with tempfile.TemporaryDirectory(dir=args.output.parent) as temp, ExitStack() as stack:
        work = Path(temp)
        original, renamed = work / "original.cnf", work / "renamed.cnf"
        raw, translated, checked = (work / f"{name}.lrat" for name in ("raw", "translated", "checked"))
        inherited = ()
        checker_fds = ()
        if args.ram_trace:
            raw_fd = os.memfd_create("w245-raw-lrat")
            stack.callback(os.close, raw_fd)
            translated_fd = os.memfd_create("w245-original-literals-lrat")
            stack.callback(os.close, translated_fd)
            raw = Path(f"/proc/self/fd/{raw_fd}")
            translated = Path(f"/proc/self/fd/{translated_fd}")
            original_fd = os.memfd_create("w245-original-cnf")
            stack.callback(os.close, original_fd)
            renamed_fd = os.memfd_create("w245-renamed-cnf")
            stack.callback(os.close, renamed_fd)
            checked_fd = os.memfd_create("w245-trimmed-lrat")
            stack.callback(os.close, checked_fd)
            original = Path(f"/proc/self/fd/{original_fd}")
            renamed = Path(f"/proc/self/fd/{renamed_fd}")
            checked = Path(f"/proc/self/fd/{checked_fd}")
            inherited = (raw_fd, renamed_fd)
            checker_fds = (original_fd, checked_fd)
        write_dimacs(original, variables, rows, identity)
        write_dimacs(renamed, variables, [rows[i-1] for i in input_ids], permutation)
        run = subprocess.run([args.cadical, *args.options.split(","),
                              "--lrat", "--no-binary", str(renamed), str(raw)], pass_fds=inherited)
        if run.returncode != 20:
            raise RuntimeError(f"Expected UNSAT exit 20, got {run.returncode}")
        restore_variable_ids(raw, translated, inverse, input_ids, len(rows))
        if not args.ram_trace:
            raw.unlink()
        trimmer.replay(original, translated, checked)
        if not args.ram_trace:
            translated.unlink()
        audited = subprocess.run([args.lrat_check, str(original), str(checked)],
                                 capture_output=True, text=True, check=True, pass_fds=checker_fds)
        print(audited.stdout, end="")
        if "c VERIFIED" not in audited.stdout.splitlines():
            raise RuntimeError("lrat-check did not confirm the final empty clause")
        proof = checked.read_bytes()
        args.output.write_bytes(gzip.compress(proof, compresslevel=9, mtime=0))
        print("seed", args.seed, "clauses", len(rows), "raw_bytes", len(proof),
              "sha256", hashlib.sha256(proof).hexdigest())


if __name__ == "__main__":
    main()
