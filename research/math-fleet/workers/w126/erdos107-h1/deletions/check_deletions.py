"""Replay the H1 deletion witnesses using the same geometric rule generator as the full search."""
from argparse import ArgumentParser
import hashlib
import importlib.util
import json
from pathlib import Path

def validate(encoder, witness_file):
    spec = importlib.util.spec_from_file_location("h1_encoder", encoder)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    units = {(a, b, c): v for a, b, c, v in module.FIXED}
    if len(units) != 7 or not units[7, 9, 10] or not units[10, 11, 12]:
        raise ValueError("Wrong orientation branch")
    variables, rows = module.instance()
    vertices = {i: set(v[1:] if v[0] == "color" else v[2:])
                for i, v in enumerate(variables, 1)}
    witnesses = json.loads(witness_file.read_text())
    if [r["deleted"] for r in witnesses] != list(range(16)):
        raise ValueError("Expected every single-point deletion in its original order")
    for record in witnesses:
        vertex = record["deleted"]
        clauses = [clause for _, clause in rows
                   if all(vertex not in vertices[abs(x)] for x in clause)]
        dimacs = f"p cnf {len(variables)} {len(clauses)}\n" + "".join(
            " ".join(map(str, clause)) + " 0\n" for clause in clauses)
        if (record["verdict"] != "SAT" or len(clauses) != record["clauses"]
                or hashlib.sha256(dimacs.encode("ascii")).hexdigest() != record["cnf_sha256"]):
            raise ValueError(f"Wrong clause set for vertex {vertex}")
        assignment = int(record["true_variables"], 16)
        if assignment.bit_length() > len(variables):
            raise ValueError(f"Unexpected variable in witness for {vertex}")
        for clause in clauses:
            if not any(bool(assignment & (1 << (abs(x) - 1))) == (x > 0) for x in clause):
                raise ValueError(f"Witness for {vertex} falsifies {clause}")
    return f"Checked satisfaction of every surviving geometric clause for all {len(witnesses)} single-vertex deletions."

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("encoder", type=Path)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    print(validate(args.encoder, args.models))
