"""Replay unbounded instances in cvc5 with its native proof checker enabled.

Use the cvc5 1.2.1 Linux x86-64 static build. The published run used the
ZIP and executable hashes recorded in cvc5-unbounded-replay.json.
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path

from replay_unbounded_squares import checked_instance, instance


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", default="cvc5")
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--corner", type=int, required=True)
    parser.add_argument("--encoding", choices=("scan", "cover"), default="scan")
    parser.add_argument("--seconds", type=int, default=100)
    parser.add_argument("--floor", type=int, default=1)
    parser.add_argument("--fixture", action="store_true")
    parser.add_argument("--input-file", type=Path)
    args = parser.parse_args()
    text = checked_instance(args.n, args.corner, args.seconds, args.encoding, args.floor)
    if args.fixture:
        text = instance(7, 6, args.seconds, data=(16, [2, 3, 4, 5, 6, 7, 9]))
    lines = [line for line in text.splitlines() if not line.startswith("(set-option :timeout")]
    text = "\n".join(lines) + "\n"
    if args.n == 1:
        # SMT-LIB requires at least two arguments to +. Z3 also accepts unary +.
        text = text.replace("(= S (+ (ite", "(= S (+ 0 (ite")
    text += "(check-sat)\n"
    if args.input_file:
        args.input_file.write_bytes(text.encode())
    command = [args.binary, "--lang=smt2", f"--tlimit-per={1000*args.seconds}"]
    if not args.fixture:
        command.extend(["--produce-proofs", "--check-proofs"])
    start = time.monotonic()
    process = subprocess.run(command, input=text, capture_output=True, text=True)
    result = dict(n=args.n, corner=args.corner, encoding=args.encoding, floor=args.floor,
                  mode="fixture" if args.fixture else "proof",
                  seconds=round(time.monotonic()-start,3), rc=process.returncode,
                  stdout=process.stdout.strip(), stderr=process.stderr.strip(),
                  input_sha256=hashlib.sha256(text.encode()).hexdigest(), command=command)
    print(json.dumps(result))
    return 0 if process.returncode==0 and result["stdout"]==("sat" if args.fixture else "unsat") else 1


if __name__ == "__main__":
    raise SystemExit(main())
