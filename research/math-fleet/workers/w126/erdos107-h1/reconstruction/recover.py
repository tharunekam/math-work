"""Reconstruct positive-hint reverse unit propagation from a finite clause table."""
import argparse
import collections
import gzip
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import time


def clause_table(source, cert, geometry=None, include_hints=False):
    sys.path.insert(0, str(geometry or source))
    spec = importlib.util.spec_from_file_location("w126_trim", source / "replay/trim.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as work:
        p = Path(work, "trace.lrat")
        p.write_bytes(gzip.decompress(cert.read_bytes()))
        _, original, used, steps = module.trim_lrat(p)
    clauses = [original[i-1][1] for i in used] + [clause for _, clause, _ in steps]
    variables = {v: idx for idx,v in enumerate(sorted({abs(x) for c in clauses for x in c}))}
    dense = [[2 * variables[abs(x)] + (x > 0) for x in c] for c in clauses]
    if include_hints:
        refs = {j:i for i,j in enumerate(used + [i for i,_,_ in steps])}
        return len(used), dense, [[refs[j] for j in hints] for _,_,hints in steps]
    return len(used), dense


def prepare(rows):
    bits = max(map(len, rows)).bit_length()
    count = [0] * bits
    occ = [0] * (2 + max(l for c in rows for l in c))
    for i, row in enumerate(rows):
        assert len(set(row)) == len(row)
        for b in range(bits):
            count[b] |= ((len(row) >> b) & 1) << i
        for lit in row:
            occ[lit] |= 1 << i
    return count, occ


def recover(rows, counts, occ, index, allowed=None):
    planes = counts.copy()
    live = (1 << index) - 1
    if allowed is not None:
        live &= allowed
    falsified = 0

    def mark(lit):
        nonlocal live, falsified
        if falsified & (1 << lit):
            return
        falsified |= 1 << lit
        live &= ~occ[lit ^ 1]
        borrow = occ[lit]
        for j, old in enumerate(planes):
            planes[j] = old ^ borrow
            borrow &= ~old

    for lit in rows[index]:
        mark(lit)
    hints = []
    while True:
        eligible = live
        for p in planes[1:]:
            eligible &= ~p
        if not eligible:
            raise ValueError(f"RUP stopped at clause {index}")
        empty = eligible & ~planes[0]
        if empty:
            hints.append(empty.bit_length()-1)
            break
        j = eligible.bit_length() - 1
        rem = [lit for lit in rows[j] if not (falsified >> lit) & 1]
        assert len(rem) == 1, (j, rem)
        hints.append(j)
        mark(rem[0] ^ 1)
    # Independently replay using only the reconstructed hints.
    blocked = set(rows[index])
    for j in hints:
        assert j < index
        rem = [lit for lit in rows[j] if lit not in blocked]
        if not rem:
            return hints
        assert len(rem) == 1
        blocked.add(rem[0] ^ 1)
    raise ValueError("hints do not finish with a conflict")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("source", type=Path)
    a.add_argument("certificate", type=Path)
    a.add_argument("--limit", type=int)
    a.add_argument("--geometry",type=Path)
    args = a.parse_args()
    n, rows = clause_table(args.source, args.certificate, args.geometry)
    planes, occ = prepare(rows)
    start = time.monotonic()
    lens = [len(recover(rows, planes, occ, i)) for i in range(n,min(n + (args.limit or len(rows)),len(rows)))]
    print(json.dumps({"original":n,"learnt":len(rows)-n,"recovered":len(lens),"max_hints":max(lens),"total_hints":sum(lens),"max_clause_length":max(map(len,rows)),"seconds":time.monotonic()-start}))
