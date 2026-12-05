"""Decode the actual Lean numeral arrays and replay the 16-point certificate with lrat-check."""

import argparse
from hashlib import sha256
import json
from multiprocessing import get_context
from pathlib import Path
import re
import subprocess
import sys

WORKER = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(WORKER / "cert"))
sys.path.insert(0, str(WORKER / "lean"))
from geometric_cnf import instance
from propagation import prepare

SOURCE_SHA = "66955d44c190467bd6294ed36807f642474c020a38f5bb78b3714e30bf24c627"
TRACE_SHA = "0137aea7d5a2efd42cb511d04d20d31ebc03fd586a224ef33a14864deef308bb"
CNF_SHA = "bf14c875b4ee9dd4f8de03e0121c9e940731973774f5665ed1ec68f8a64ef46a"
INPUTS, LEARNED, WIDTH, CLASSES = 7039, 10003, 42, 40


def tables(source):
    arrays = {name: [int(x, 0) for x in contents.split(",")]
              for name, contents in re.findall(r"^def (physical|litA|litB|lit\d+|rowAdvice) : Array Nat := #\[(.+)\]$", source, re.M)}
    words = [word for i in range((INPUTS + LEARNED + 127) // 128) for word in arrays["lit" + str(i)]]
    if len(words) != INPUTS + LEARNED:
        raise ValueError("wrong database size")
    decoded = []
    for row_id, word in enumerate(words):
        row = []
        while word > 1:
            if word % 2 == 0:
                pos = (word >> 1) % 32
                literal = (arrays["litA"][row_id // 256] >> (11 * pos)) % 2048
                word >>= 6
            elif word % 4 == 1:
                pos = (word >> 2) % 64
                literal = (arrays["litB"][row_id // 256] >> (11 * pos)) % 2048
                word >>= 8
            else:
                literal = (word >> 2) % 2048
                word >>= 13
            row.append(literal)
        if word != 1:
            raise ValueError("invalid end marker")
        decoded.append(row)
    return arrays, decoded


def replay_step(row_id):
    j = row_id - INPUTS
    advice = (packed[j // 64] >> (WIDTH * (j % 64))) % (1 << WIDTH)
    live = (1 << row_id) - 1
    for k, forbidden in enumerate(class_rows):
        if not ((advice >> k) & 1):
            live &= ~forbidden
    preferred = (priority << ((advice >> CLASSES) - 1)) if advice >> CLASSES else 0
    false = 0
    counts = initial_counts.copy()

    def mark(literal):
        nonlocal live, false
        if (false >> literal) & 1:
            return
        false |= 1 << literal
        live &= ~occurrence[literal ^ 1]
        borrow = live & occurrence[literal]
        for i, plane in enumerate(counts):
            counts[i] = plane ^ borrow
            borrow &= ~plane

    for literal in rows[row_id]:
        mark(literal)
    chain = []
    for _ in range(len(occurrence)):
        candidates = live
        for plane in counts[1:]:
            candidates &= ~plane
        conflicts = candidates & ~counts[0]
        if conflicts:
            chain.append(conflicts.bit_length() - 1)
            break
        if not candidates:
            raise ValueError(f"blocked propagation at clause {row_id}")
        antecedent = ((candidates & preferred) or candidates).bit_length() - 1
        unit, = [literal for literal in rows[antecedent] if not ((false >> literal) & 1)]
        chain.append(antecedent)
        mark(unit ^ 1)
    else:
        raise ValueError(f"propagation exceeded fuel at clause {row_id}")
    words = [indices[row_id], *formal_rows[row_id], 0, *(indices[a] for a in chain), 0]
    return len(chain), (" ".join(map(str, words)) + "\n").encode()


def main():
    global rows, packed, occurrence, initial_counts, class_rows, indices, formal_rows, priority
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="built drat-trim/lrat-check executable")
    parser.add_argument("work", type=Path, help="directory for the DIMACS file and replay receipt")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    raw = Path(__file__).with_name("Candidate.lean").read_bytes()
    if sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected Lean source")
    source = raw.decode()
    arrays, rows = tables(source)
    physical = arrays["physical"]
    packed = arrays["rowAdvice"]
    if len(packed) != (LEARNED + 63) // 64 or rows[-1]:
        raise ValueError("invalid learned-clause table or final clause")
    hot = int(re.search(r"def hotVars : Nat := (0x[0-9a-f]+)", source)[1], 0)
    priority = int(re.search(r"if classIndex = 0 then 0 else (0x[0-9a-f]+)", source)[1], 0)
    labels, geom = instance()
    atom_ids = {(4096 if kind == "auxiliary" else 0) + 256*a + 16*b + c: i
                for i, (kind, a, b, c) in enumerate(labels, 1)}
    geom_ids = {tuple(clause): i for i, (_, clause) in enumerate(geom, 1)}
    formal_rows = [[(1 if literal % 2 else -1) * atom_ids[physical[literal // 2]] for literal in row]
                   for row in rows]
    indices = [geom_ids[tuple(row)] for row in formal_rows[:INPUTS]]
    indices += list(range(len(geom) + 1, len(geom) + 1 + LEARNED))
    occurrence, initial_counts = prepare(rows, 2 * len(physical))
    class_rows = [0] * CLASSES
    for variable in range(len(physical)):
        k = 0 if (hot >> variable) & 1 else 1 + variable % (CLASSES - 1)
        class_rows[k] |= occurrence[2*variable] | occurrence[2*variable+1]
    cnf = args.work / "geometry.cnf"
    with cnf.open("w") as out:
        print("p cnf", len(labels), len(geom), file=out)
        for _, clause in geom:
            print(*clause, 0, file=out)
    if sha256(cnf.read_bytes()).hexdigest() != CNF_SHA:
        raise ValueError("fixed geometry changed")

    command = [str(args.checker.resolve()), str(cnf.resolve())]
    process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    digest = sha256()
    total = maximum = 0
    with get_context("fork").Pool(args.jobs) as pool:
        for length, line in pool.imap(replay_step, range(INPUTS, len(rows)), chunksize=12):
            process.stdin.write(line)
            digest.update(line)
            total += length
            maximum = max(maximum, length)
    process.stdin.close()
    log = process.stdout.read().decode()
    exit_code = process.wait()
    if exit_code or "c VERIFIED" not in log or digest.hexdigest() != TRACE_SHA:
        raise RuntimeError((exit_code, digest.hexdigest(), log))
    data = {"candidate_sha256": SOURCE_SHA, "geometry_sha256": CNF_SHA, "trace_sha256": TRACE_SHA,
            "learned_steps": LEARNED, "geometric_inputs": INPUTS, "propagation_clauses": total,
            "longest_chain": maximum, "command": command, "exit_code": exit_code, "stdout": log,
            "lean_kernel_verified": False}
    (args.work / "receipt.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data))


if __name__ == "__main__":
    main()
