"""Check the full-exponent order table and receipts. Recompile using the pinned Lean environment."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[4] / "lemmas"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ["Repeated41FullBinaryOrderD20", "Repeated41FullBinaryCofactorD20",
           "Repeated41FullBinaryPhysicalD20", "Repeated41BinaryPartitionD20"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return sha256(data).hexdigest()


def validate_rows():
    summary = json.loads((HERE / "catalogue-summary.json").read_text())
    source = (SRC / "Repeated41CatalogueRowsDataD20.lean").read_bytes()
    assert digest(source) == summary["verified_original_row_source_sha256"]
    values = []
    kinds = Counter()
    split_factors = Counter()
    for p, kind, arguments in re.findall(r"^  \((\d+), \.(\w+)((?: \d+)*)\)", source.decode(), re.M):
        p = int(p)
        args = [int(x) for x in arguments.split()]
        values.append(p)
        kinds[kind] += 1
        if kind == "two":
            assert p == 2
        elif kind == "five":
            assert p == 5
        elif kind == "odd":
            n, = args
            assert p > 2 and n % 2 == 1 and n < 2**40 and pow(4, n, p) == 1
        elif kind == "small":
            n, = args
            assert 0 < n < 2657 and 16 % p != 1 and pow(16, n, p) == 1
        elif kind == "split":
            a, b = args
            assert 2 <= a < 2657 and a*b < 2**40
            assert 16 % p != 1 and pow(16, a*b, p) == 1
            assert pow(16, a, p) != 1 and pow(16, b, p) != 1
            split_factors[a] += 1
        elif kind == "exceptional":
            assert p == 4434496357 and 16 % p != 1 and pow(16, 369541363, p) == 1
        else:
            raise ValueError(kind)
    assert len(values) == summary["rows"] == 317 and len(set(values)) == summary["distinct_values"] == 307
    for exponent, expected in summary["examples"].items():
        assert [p for p in sorted(set(values)) if (pow(4, int(exponent), p) + 1) % p == 0] == expected
    assert kinds == summary["row_kinds"] and max(split_factors) == summary["largest_split_first_factor"] == 149
    assert dict(split_factors) == {int(k): v for k, v in summary["split_first_factor_multiplicities"].items()}


def audits(module, source, output):
    expected = {module + "." + x for x in re.findall(r"^#print axioms (\w+)$", source, re.M)}
    found = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", output):
        if name in found:
            raise ValueError(name)
        found[name] = {q.strip() for q in axioms.split(",")}
    assert expected and expected == set(found)
    assert all(names <= ALLOWED for names in found.values())
    return len(found)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, type=Path, metavar=("MATHLIB", "OUTPUT"),
                        help="recompile with the existing verified project objects on LEAN_PATH")
    args = parser.parse_args()
    validate_rows()
    print("317 modular-order rows independently checked", flush=True)
    if args.replay:
        mathlib, build = (p.resolve() for p in args.replay)
        assert subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip() == MATHLIB
        assert PIN in subprocess.check_output(["lean", "--version"], text=True)
        build.mkdir(exist_ok=True, parents=True)
        if any(build.iterdir()):
            raise ValueError("Use an empty output directory")
        imports = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *imports]), LEAN_NUM_THREADS="1")
    for module in MODULES:
        s = SRC / (module + ".lean")
        rec = json.loads((HERE / (module + ".json")).read_text())
        assert rec["complete"] and rec["module"] == module and rec["source_sha256"] == digest(s.read_bytes())
        assert (rec["lean_commit"], rec["mathlib_commit"]) == (PIN, MATHLIB)
        commands = {"compiler": ["lean", "--root=.", "-j1", "-DElab.async=false", "-M3100", "-DwarningAsError=true",
                                 "-o", module + ".olean", module + ".lean"],
                    "kernel": ["leanchecker", "-v", module]}
        count = audits(module, s.read_text(), rec["compiler"]["stdout_stderr"])
        assert re.fullmatch("[a-f0-9]{64}", rec["object_sha256"])
        if args.replay:
            shutil.copyfile(s, build / s.name)
        for kind, command in commands.items():
            step = rec[kind]
            assert step["exit"] == 0 and step["command"] == command
            assert step["log_sha256"] == digest(step["stdout_stderr"].encode())
            if args.replay:
                proc = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                (build / (module + "." + kind + ".log")).write_bytes(proc.stdout)
                if proc.returncode:
                    print(proc.stdout.decode())
                    raise SystemExit(proc.returncode)
                if kind == "compiler":
                    audits(module, s.read_text(), proc.stdout.decode())
        print(f"{module}: {count} named audits, compiler and kernel verified", flush=True)


if __name__ == "__main__":
    main()
