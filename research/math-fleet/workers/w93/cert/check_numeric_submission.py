"""Reconstruct the integer tables in the single-file H3 proof from the archived LRAT."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

WORKER = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(WORKER), str(WORKER / "replay")]
from trim import trim_lrat


def nat_array(source, name):
    found = re.search(r"^def " + name + r" : Array Nat := #\[([^\n]*)\]$", source, re.M)
    if found is None:
        raise ValueError("missing numeral array " + name)
    return [int(value, 0) for value in found[1].split(",") if value]


def checked_table(source, name, rows, width, common_bits, next_bits):
    common = nat_array(source, name + "A")
    occasional = nat_array(source, name + "B")
    packed = []
    for index in range((len(rows) + 63) // 64):
        packed.extend(nat_array(source, name + str(index)))
    if len(packed) != len(rows):
        raise ValueError("wrong number of " + name + " rows")
    mask = (1 << width) - 1
    for index, (code, expected) in enumerate(zip(packed, rows)):
        actual = []
        while code > 1:
            if code % 2 == 0:
                rank = (code >> 1) % (1 << common_bits)
                symbol = (common[index // 256] >> (rank * width)) & mask
                code >>= common_bits + 1
            elif code % 4 == 1:
                rank = (code >> 2) % (1 << next_bits)
                symbol = (occasional[index // 256] >> (rank * width)) & mask
                code >>= next_bits + 2
            else:
                symbol = (code >> 2) & mask
                code >>= width + 2
            actual.append(symbol)
        if code != 1 or actual != expected:
            raise ValueError(f"{name} row {index} disagrees with the archived LRAT")


def main():
    raw = gzip.decompress((WORKER / "cert/H3.lrat.gz").read_bytes())
    digest = hashlib.sha256(raw).hexdigest()
    if digest != "ce1761ce58e4a617f0786d5e21baa8de8ae5cc034140d11960e3422d403e92f8":
        raise ValueError("LRAT digest mismatch")
    with tempfile.TemporaryDirectory() as directory:
        certificate = Path(directory) / "H3.lrat"
        certificate.write_bytes(raw)
        _, rows, inputs, steps = trim_lrat(certificate)
    clauses = [rows[i-1][1] for i in inputs] + [clause for _, clause, _ in steps]
    variables = sorted({abs(value) for clause in clauses for value in clause})
    dense = {value: index for index, value in enumerate(variables)}
    offsets = {ident: index for index, ident in enumerate(inputs + [i for i, _, _ in steps])}
    literals = [[2 * dense[abs(v)] + int(v > 0) for v in row] for row in clauses]
    reasons = [[offsets[j] for j in hints] for _, _, hints in steps]
    source_path = next((WORKER / "proofs").glob("*.lean"))
    source = source_path.read_text()
    checked_table(source, "lit", literals, 11, 5, 6)
    checked_table(source, "reason", reasons, 14, 7, 8)
    print(json.dumps({
        "original_cnf_rows": len(rows), "used_inputs": len(inputs), "learned_clauses": len(steps),
        "hint_references": sum(map(len, reasons)), "variables": len(variables),
        "certificate_sha256": digest, "standalone_source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest()
    }, indent=2))

if __name__ == "__main__":
    main()
