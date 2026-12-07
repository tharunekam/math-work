#!/usr/bin/env python3
"""Export the packed certificate in the pinned H3 Lean proof as DIMACS and LRAT."""

import argparse
import hashlib
import re
from pathlib import Path


SOURCE_SHA256 = "7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f"
ATOMS = 560
INPUTS = 3539
STEPS = 2641
LAST_ROW = INPUTS + STEPS - 1  # Also the first dictionary symbol, in Lean's zero-based encoding.
RULES = 3724
HINTS = 79886
ATOM_ARRAY = re.compile(r"^def physical : Array Nat := #\[([^\]\n]+)\]$", re.MULTILINE)
PAGE = re.compile(r"^def (lit|reason|pair)([0-9]+) : Array Nat := #\[([^\]\n]+)\]$", re.MULTILINE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def numbers(text):
    return [int(token, 0) for token in text.split(",")]


def table(source, family, size, page_size):
    words = []
    for kind, index, text in PAGE.findall(source):
        if kind != family:
            continue
        page = numbers(text)
        require(int(index) * page_size == len(words), f"unexpected {family} page {index}")
        require(len(page) == min(page_size, size - len(words)), f"wrong length for {family}{index}")
        words.extend(page)
    require(len(words) == size, f"{family} has {len(words)} words, expected {size}")
    return words


def unpack(word, width, limit):
    """Lean's little-endian fields, followed by a single high sentinel bit."""
    values = []
    mask = (1 << width) - 1
    while word > 1 and len(values) < limit:
        values.append(word & mask)
        word >>= width
    require(word == 1, "invalid packed sentinel or row exceeds its width limit")
    return values


def validate_atoms(source):
    matches = ATOM_ARRAY.findall(source)
    require(len(matches) == 1, "expected one physical atom table")
    atoms = numbers(matches[0])
    require(len(atoms) == ATOMS and atoms == sorted(set(atoms)), "wrong physical atom table")
    for n in atoms:
        a, b, c = n >> 8, (n >> 4) & 15, n & 15
        if a < 16:
            require(0 <= a < b < c, f"invalid physical orientation ID {n}")
        else:
            require(1 <= a - 16 <= 4 and b < c, f"invalid physical endpoint ID {n}")


def dictionary(source):
    """Expand rules in definition order, as Lean's 'expand 6' does."""
    words = table(source, "pair", (RULES + 15) // 16, 64)
    expansions = []
    depths = []
    for word in words:
        pairs = unpack(word, 28, 16)
        require(len(pairs) == min(16, RULES - len(expansions)), "wrong dictionary word length")
        for pair in pairs:
            row = []
            depth = 1
            for symbol in (pair & 0x3fff, pair >> 14):
                if symbol < LAST_ROW:
                    row.append(symbol)
                else:
                    index = symbol - LAST_ROW
                    require(index < len(expansions), "forward reference in dictionary")
                    row.extend(expansions[index])
                    depth = max(depth, 1 + depths[index])
            require(depth <= 6, "dictionary exceeds Lean expansion depth")
            expansions.append(row)
            depths.append(depth)
    return expansions


def dimacs_row(values):
    return " ".join(map(str, values)) + " 0\n"


def export(source):
    validate_atoms(source)
    expansions = dictionary(source)
    clauses = []
    for word in table(source, "lit", INPUTS + STEPS, 128):
        literals = unpack(word, 11, 42)
        require(all(lit < 2 * ATOMS for lit in literals), "literal outside dense atom range")
        # Lean's sign is true for an odd symbol; DIMACS variables start at one.
        clauses.append([(lit // 2 + 1) * (1 if lit % 2 else -1) for lit in literals])
    require(all(clauses[:-1]) and not clauses[-1], "expected exactly one terminal empty clause")

    cnf = f"p cnf {ATOMS} {INPUTS}\n" + "".join(dimacs_row(row) for row in clauses[:INPUTS])
    proof = []
    hint_count = 0
    for i, word in enumerate(table(source, "reason", STEPS, 128), start=INPUTS):
        reasons = []
        for token in unpack(word, 14, 77):
            if token < LAST_ROW:
                reasons.append(token)
            else:
                index = token - LAST_ROW
                require(index < len(expansions), "unknown dictionary reason")
                reasons.extend(expansions[index])
        require(reasons and all(r < i for r in reasons), f"missing or forward LRAT hint at row {i + 1}")
        hint_count += len(reasons)
        # Preserve dictionary expansion order; convert all row references to one-based LRAT IDs.
        proof.append(dimacs_row([i + 1, *clauses[i], 0, *(r + 1 for r in reasons)]))
    require(hint_count == HINTS, f"expected {HINTS} LRAT hints, found {hint_count}")
    return {"embedded.cnf": cnf.encode("ascii"), "embedded.lrat": "".join(proof).encode("ascii")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="committed W9061567 Target.lean")
    parser.add_argument("destination", type=Path, help="directory for embedded.cnf and embedded.lrat")
    args = parser.parse_args()
    raw = args.target.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == SOURCE_SHA256, f"unexpected Target.lean SHA-256: {digest}")
    outputs = export(raw.decode("utf-8"))
    args.destination.mkdir(parents=True, exist_ok=True)
    for name, data in outputs.items():
        path = args.destination / name
        path.write_bytes(data)
        print(f"{hashlib.sha256(data).hexdigest()}  {path}  ({len(data)} bytes)")


if __name__ == "__main__":
    main()
