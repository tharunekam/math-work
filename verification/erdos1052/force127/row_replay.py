"""Check each force127 numerical obligation in fresh stock Lean processes.

python row_replay.py NumericReplay.lean PLANS OUTPUT [--root with107] [--size 20]
Each accepted interval writes its source, kernel axiom output and a JSON receipt.
Time-limited or interrupted batches are subdivided and can be resumed by rerunning.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument("core", type=Path)
parser.add_argument("plans", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--lean", default="lean")
parser.add_argument("--root", choices=("with107", "no107"), action="append")
parser.add_argument("--size", type=int, default=20)
parser.add_argument("--seconds", type=int, default=180)
args = parser.parse_args()
args.output.mkdir(parents=True, exist_ok=True)
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
prefix = args.core.read_text().split("#eval smallPureCheck")[0]
prefix = prefix.replace("eagerChildrenWith (childrenCombinedFast isComposite)", "childrenCombinedFast isComposite")


def literal(state):
    tokens, exponent, lower = state
    return "⟨[" + ",".join(map(str, tokens)) + f"],{exponent},{lower}⟩"


def check(root, rows, first, last):
    name = f"{root}-{first:04}-{last:04}"
    source = args.output / (name + ".lean")
    receipt = args.output / (name + ".json")
    terms = []
    for i in range(first, last):
        row = rows[i]
        terms.append(f"private def t{i} : State := {literal(row['s'])}")
        if row["kids"] is None:
            proposition = f"leaf t{i} = true"
            tactic = "decide +kernel"
        else:
            children = ",".join(literal(rows[j]["s"]) for j in row["kids"])
            proposition = f"next t{i} = some [{children}]"
            tactic = "rfl"
        terms.extend((f"theorem r{i} : {proposition} := by {tactic}", f"#print axioms r{i}"))
    text = prefix + "\n" + "\n".join(terms) + "\n"
    digest = hashlib.sha256(text.encode()).hexdigest()
    if receipt.is_file():
        saved = json.loads(receipt.read_text())
        if saved["sha256"] == digest and saved["lean"] == version and saved["ok"]:
            return True
    source.write_text(text)
    log = args.output / (name + ".log")
    start = time.monotonic()
    try:
        with log.open("w") as stream:
            result = subprocess.run([args.lean, "-j1", "-DElab.async=false", str(source)],
                                    stdout=stream, stderr=subprocess.STDOUT, timeout=args.seconds)
        code = result.returncode
    except subprocess.TimeoutExpired:
        code = 124
    messages = log.read_text().splitlines()
    ok = code == 0 and len(messages) == last-first and all(
        f".r{i}' " in message and "axioms" in message and "sorryAx" not in message
        for i, message in zip(range(first, last), messages)
    )
    print(name, code, round(time.monotonic() - start, 2), ok, flush=True)
    receipt.write_text(json.dumps({"root": root, "first": first, "last_exclusive": last, "ok": ok,
                                   "exit": code, "lean": version, "sha256": digest,
                                   "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest()}) + "\n")
    if ok or last == first + 1:
        return ok
    middle = (first + last) // 2
    left = check(root, rows, first, middle)
    right = check(root, rows, middle, last)
    return left and right


passed = True
for root in args.root or ("with107", "no107"):
    rows = json.loads(gzip.decompress((args.plans / f"{root}.plan.json.gz").read_bytes()))["states"]
    for begin in range(0, len(rows), args.size):
        if not check(root, rows, begin, min(len(rows), begin + args.size)):
            passed = False
raise SystemExit(0 if passed else 1)
