"""Replay the H4096 extension or extend a verified prefix by weighted local search."""
import argparse
import hashlib
import json
import random
import subprocess
import time
from pathlib import Path

import search


REPLAY_INPUT = "98c7334d2292dc002d961ca4372147b3bd595bb631f61b76e06413045eae8145"
REPLAY_OUTPUT = "73e964401d5f538d66579eb13405cc7601a148f716ebdec7e6210cb276dbe31c"
# (fixed-below cutoff, target horizon, MT19937 seed)
REPLAY = (
    (3118, 3984, 261226),
    (3514, 4000, 261227),
    (2900, 4016, 261228),
    (3446, 4032, 261229),
    (3182, 4056, 261230),
    (3586, 4080, 261231),
    (2980, 4096, 261232),
)


def trial(binary, points, cut, target, seed, seconds):
    fields = [cut, target, seconds, seed, len(points), *points]
    command = subprocess.run([str(binary.resolve())], input=" ".join(map(str, fields)),
                             text=True, capture_output=True)
    print(f"target={target} cut={cut} seed={seed} {command.stderr.strip()}", flush=True)
    if command.returncode == 1:
        return None
    command.check_returncode()
    result = list(map(int, command.stdout.split()))
    if [v for v in result if v < cut] != [v for v in points if v < cut]:
        raise ValueError("The returned candidate changed a fixed membership bit")
    search.verify(search.certificate(target, result), dyadic=False)
    return result


def replay(args):
    if hashlib.sha256(args.input.read_bytes()).hexdigest() != REPLAY_INPUT:
        raise ValueError("The replay requires the exact archived H3968 certificate")
    _, points = search.read(args.input, dyadic=False)
    for cut, target, seed in REPLAY:
        points = trial(args.binary, points, cut, target, seed, args.seconds)
        if points is None:
            raise RuntimeError(f"Replay at horizon {target} did not finish in the supplied time")
        search.record(args.output, target, points, dyadic=False)
    source = json.dumps(search.certificate(4096, points), separators=(",", ":")) + "\n"
    actual = hashlib.sha256(source.encode("utf-8")).hexdigest()
    if actual != REPLAY_OUTPUT:
        raise RuntimeError(f"Verified H4096 candidate differs from archived replay: {actual}")
    print(f"replayed SHA256 {actual}")


def extend(args):
    if args.seconds <= 0 or args.budget <= 0 or args.fixed_below < 0:
        raise ValueError("Expected positive time limits and a nonnegative fixed cutoff")
    h, points = search.read(args.input, dyadic=False)
    if args.output.exists():
        saved_h, saved = search.read(args.output, dyadic=False)
        if saved_h > h:
            if [x for x in saved if x < args.fixed_below] != [x for x in points if x < args.fixed_below]:
                raise ValueError("The output belongs to a different fixed prefix")
            h, points = saved_h, saved
    if args.fixed_below > h:
        raise ValueError("Only certified input positions can be fixed in advance")
    rng = random.Random(args.seed)
    deadline = time.monotonic() + args.budget
    steps = [32, 32, 16, 24, 16, 8, 8, 48]
    failures = 0
    while h < args.target and time.monotonic() < deadline:
        step = min(steps[failures % len(steps)], args.target - h)
        target = min(h + step, 256 * (h // 256 + 1))
        distance = rng.choice([360, 480, 600, 780, 940, 1120, 1450, h // 2])
        cut = max(args.fixed_below, (target + 1) // 2, h - distance)
        seconds = min(args.seconds, max(1, int(deadline - time.monotonic())))
        result = trial(args.binary, points, cut, target, rng.randrange(1, 2**30), seconds)
        if result is None:
            failures += 1
            continue
        h, points = target, result
        failures = 0
        search.record(args.output, h, points, dyadic=False)
    print(f"verified horizon {h}; requested horizon {args.target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    rep = sub.add_parser("replay")
    ext = sub.add_parser("extend")
    for cmd in (rep, ext):
        cmd.add_argument("input", type=Path)
        cmd.add_argument("output", type=Path)
        cmd.add_argument("--binary", type=Path, required=True)
        cmd.add_argument("--seconds", type=int, default=60 if cmd is rep else 8,
                         help="Maximum wall-clock seconds for one trial")
    ext.add_argument("--target", type=int, required=True)
    ext.add_argument("--fixed-below", type=int, default=0)
    ext.add_argument("--budget", type=int, required=True, help="Total wall-clock seconds")
    ext.add_argument("--seed", type=int, default=7123)
    args = parser.parse_args()
    if args.mode == "replay":
        replay(args)
    else:
        extend(args)


if __name__ == "__main__":
    main()
