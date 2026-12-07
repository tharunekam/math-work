"""Construct and independently replay the 15-label resolution certificate.

Run 'node solve.cjs 15 --fix' before rebuilding the archived proof.
The check command needs only the text payload and encode.py.
"""
import argparse
import base64
import hashlib
import json
import struct
from pathlib import Path

from encode import encode


HERE = Path(__file__).parent
CNF_VARIABLES, ORIGINAL = encode(15)
ORIGINAL.append([1])  # WLOG by global color complement
PROOF = HERE / "h1-15-fixed.res.b64"


def resolve(left, right):
    pivots = [literal for literal in right if -literal in left]
    if len(pivots) != 1:
        raise ValueError(f"expected one complementary pair, got {len(pivots)}")
    pivot = pivots[0]
    return (left - {-pivot}) | (right - {pivot})


def derive(database, parents):
    if not parents or any(i < 1 or i > len(database) for i in parents):
        raise ValueError("missing or forward parent reference")
    clause = database[parents[0] - 1]
    for reference in parents[1:]:
        clause = resolve(clause, database[reference - 1])
    return clause


def pack(lrat=HERE / "h1-15-fixed.lrat.json"):
    database = list(map(frozenset, ORIGINAL))
    payload = bytearray()
    rows = json.loads(lrat.read_text())
    for clause_id, target, hints in rows:
        if clause_id != len(database) + 1:
            raise ValueError("nonconsecutive proof clause ID")
        parents = list(reversed(hints))
        derived = derive(database, parents)
        if not derived.issubset(target):
            raise ValueError("wrong RUP hint reversal")
        extras = [literal for literal in target if literal not in derived]
        payload.extend((len(parents), len(extras)))
        words = parents + [2 * abs(lit) + int(lit < 0) for lit in extras]
        payload.extend(struct.pack("<" + "H" * len(words), *words))
        database.append(frozenset(target))
    return bytes(payload)


def replay(payload):
    database = list(map(frozenset, ORIGINAL))
    offset = records = parent_refs = weakening_literals = 0
    while offset < len(payload):
        nparents, nextras = struct.unpack_from("BB", payload, offset)
        offset += 2
        nwords = nparents + nextras
        words = struct.unpack_from("<" + "H" * nwords, payload, offset)
        offset += 2 * nwords
        parents = words[:nparents]
        clause = derive(database, parents)
        for code in words[nparents:]:
            variable = code // 2
            if not 1 <= variable <= CNF_VARIABLES:
                raise ValueError("invalid weakening literal")
            clause = clause | {-variable if code % 2 else variable}
        database.append(clause)
        records += 1
        parent_refs += nparents
        weakening_literals += nextras
    if offset != len(payload) or not records or database[-1]:
        raise ValueError("proof has no final empty clause")
    return dict(variables=CNF_VARIABLES, base_clauses=len(ORIGINAL),
                records=records, parent_refs=parent_refs,
                weakening_literals=weakening_literals, proof_bytes=len(payload),
                proof_sha256=hashlib.sha256(payload).hexdigest(),
                final_id=len(database), final_clause=[])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["pack", "check"])
    parser.add_argument("--small", action="store_true")
    args = parser.parse_args()
    prefix = "h1-15-fixed-small" if args.small else "h1-15-fixed"
    proof_file = HERE / (prefix + ".res.b64")
    if args.operation == "pack":
        payload = pack(HERE / (prefix + ".lrat.json"))
        stats = replay(payload)
        proof_file.write_bytes(base64.b64encode(payload) + b"\n")
    else:
        payload = base64.b64decode(proof_file.read_bytes().strip(), validate=True)
        stats = replay(payload)
    print(json.dumps(stats, sort_keys=True))

