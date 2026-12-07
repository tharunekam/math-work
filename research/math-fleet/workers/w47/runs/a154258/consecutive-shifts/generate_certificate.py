"""Generate a finite transition certificate for the stock Lean kernel."""
import argparse
from pathlib import Path

from check_clusters import INITIAL, next_states

BASE = 524288
CHUNK = 32


def pack(carry):
    u, v, linear, stage, phase = carry
    assert -42 <= u <= 42 and -42 <= v <= 42
    return ((((u + 42) * 85 + v + 42) * 3 + linear) * 4 + stage) * 6 + phase


def key(state):
    i, tag, live = state
    ordered = sorted(map(pack, live))
    assert len(ordered) <= 36 and all(0 <= x < BASE for x in ordered)
    code = 1
    for value in reversed(ordered):
        code = BASE * code + value
    return i + 12 * (tag + 9 * code)


def graph():
    start = (0, 0, frozenset({INITIAL}))
    index, queue, targets = {start: 0}, [start], []
    for phase, tag, live in queue:
        edges = []
        for digit in (0, 1):
            child = frozenset(y for x in live for y in next_states(x, phase, digit))
            dest = ((phase - 1) % 12, min(8, 2 * tag + digit), child)
            if dest not in index:
                index[dest] = len(queue)
                queue.append(dest)
            edges.append(index[dest])
        targets.append(edges)
    codes = list(map(key, queue))
    assert len(codes) == len(set(codes)) == 9626
    return codes, targets


HEADER = """module
prelude
public import ShiftMachine
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SunA154258.ConsecutiveShifts.Certificate
open SunA154258.ConsecutiveShifts.Machine
"""
END = "end SunA154258.ConsecutiveShifts.Certificate\n"


def export(out, select=None):
    out.mkdir(parents=True, exist_ok=True)
    codes, targets = graph()
    blocks = (len(codes) + CHUNK - 1) // CHUNK
    chosen = range(blocks) if select is None else select
    for block in chosen:
        start = block * CHUNK
        values = []
        for row in range(start, min(start + CHUNK, len(codes))):
            a, b = targets[row]
            values.append(f"({codes[row]}, {codes[a]}, {codes[b]})")
        name = f"ShiftRows{block:03d}"
        body = HEADER + f"\ndef rows{block:03d} : List (Nat × Nat × Nat) := [\n  "
        body += ",\n  ".join(values) + "]\n"
        body += f"\ntheorem checked{block:03d} : rows{block:03d}.all (fun r => checkRow r.1 r.2.1 r.2.2) = true := by decide +kernel\n"
        body += f"#print axioms checked{block:03d}\n" + END
        (out / (name + ".lean")).write_text(body)
    return blocks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--blocks", nargs="+", type=int)
    args = parser.parse_args()
    print(export(args.out, args.blocks))
