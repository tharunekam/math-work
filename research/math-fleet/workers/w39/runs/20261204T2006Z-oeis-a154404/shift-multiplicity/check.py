"""Verify the global representation cap from the original registered definitions."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent
REVIEW = RUN / "review/kernel-47453029517"
ENTRY = "W39ShiftMultiplicity"
NAMES = [
    "catalan_index", "mem_pairs", "catalan_recurrence", "catalan_triples", "band_index",
    "catalan_injective", "fib_band_unique", "cat_band_unique", "lies_in_band", "small_table",
    "small_card", "card_le_two", "pairs_three", "card_three", "registered_residual", "registered_mem",
    "prime_fiber", "indexed_le_twice_distinct",
]


def pinned(path, expected):
    data = path.read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != expected:
        raise ValueError(f"unrecognized blob {path}: {actual}")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    args = parser.parse_args()
    output = args.results.resolve()
    output.mkdir(parents=True, exist_ok=True)
    helper = RUN / "two-row/check.py"
    pinned(helper, "6d9c818c5983591ffeb7790962875228b86971d1")
    spec = importlib.util.spec_from_file_location("kernel_runner", helper)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    previous = json.loads(pinned(REVIEW / "result-from-runner-stdout.json",
                                 "8181cb986b401a44208eee061023cae09cc244c1"))
    support = previous["commands"][:4]
    inputs = ["OMAStatements/S_oeis_a154404", "ResidualCertificate", "BoundedCount", "WitnessLower"]
    if [c["module"] for c in support] != inputs:
        raise ValueError("archived support modules differ")
    for row in support:
        name = row["module"] + ".lean"
        src = (REVIEW / "artifact" / name).read_bytes()
        if row["exit"] != 0 or hashlib.sha256(src).hexdigest() != row["source_sha256"]:
            raise ValueError("incorrect accepted source for " + name)
        dest = output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(src)
    source = (HERE / (ENTRY + ".lean")).read_bytes()
    if re.search(rb"\b(?:axiom|sorry|admit|native_decide|of_decide_eq_true_trustReduction)\b", source):
        raise ValueError("unexpected kernel source token")
    (output / (ENTRY + ".lean")).write_bytes(source)
    compiler, version, env = runner.checked_environment(args.formal.resolve(), output)
    for name in [*inputs, ENTRY]:
        runner.run_module(name, compiler, env, output, False)
    log = (output / (ENTRY + ".log")).read_text()
    print(log, end="", flush=True)
    axioms = {}
    for n in NAMES:
        name = ENTRY + "." + n
        pattern = r"^'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
        matches = re.findall(pattern, log, re.M)
        if len(matches) != 1:
            raise ValueError("missing or duplicate axiom report for " + name)
        values = sorted(s.strip() for s in matches[0].split(",") if s.strip())
        if not set(values) <= runner.ALLOWED:
            raise ValueError(f"unexpected axioms for {name}: {values}")
        axioms[name] = values
    commands = [json.loads(v) for v in (output / "commands.jsonl").read_text().splitlines()]
    if [v["module"] for v in commands] != [*inputs, ENTRY] or any(v["exit"] != 0 for v in commands):
        raise ValueError("kernel trace differs from plan")
    result = {
        "status": "kernel_checked", "scope": "every Fibonacci plus Catalan shift has at most two registered index pairs",
        "sharp_at_shift": 3, "pairs_at_three": [[2, 2], [3, 1]], "registered_statement": runner.STATEMENT,
        "toolchain": version, "formal_commit": runner.FORMAL, "mathlib_commit": runner.MATHLIB,
        "root_established": False, "official_checked": False, "commands": commands, "axioms": axioms,
    }
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
