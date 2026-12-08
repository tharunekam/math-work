"""Replay the one binary word W05 could not finish in checkpoint 41."""
import ast
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
import time

SOURCE = Path("research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899")
CP41 = SOURCE / "resume_20261206/w05-hosted-47704088500-1"

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def main():
    audit_path = SOURCE / "resume_20261205/guarded_256_33/audit_256.py"
    expected = "c45d375119571d8437c64384377a27fd10604e4f"
    assert git_blob(audit_path.read_bytes()) == expected
    spec = importlib.util.spec_from_file_location("w05_audit", audit_path)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)

    # Import only the pure second path construction; the whole historical
    # launcher would acquire and release the previous worker's reservations.
    previous = ast.parse((CP41 / "guarded_research.py").read_text())
    path_code, = [node for node in previous.body if isinstance(node, ast.FunctionDef)
                  and node.name == "path_lengths"]
    namespace = {"Counter": Counter, "deque": deque, "combinations": combinations}
    exec(compile(ast.Module(body=[path_code], type_ignores=[]),
                 "W05 independent path reconstruction", "exec"), namespace)
    rows = json.loads((CP41 / "retry-results41.json").read_text())
    assert len(rows) == 8
    row, = [candidate for candidate in rows if candidate.get("unresolved")]
    J, mask, word = tuple(row["J"]), row["mask"], row["word"]
    assert (J, mask, word) == ((0, 1, 4), 19, "0110100110220")
    independently_computed = namespace["path_lengths"](J, mask, word)
    assert len(independently_computed) == 26
    assert independently_computed == audit.coordinate_lengths(J, mask, word)
    print("All 26 path-length expressions agree.", flush=True)
    start = time.monotonic()
    counts, survivors = audit.verify(J, mask, word, row["ranks"])
    outcome = {
        "parent": "cf7149ac5323605ee65efe96c7904247474ee08a",
        "target": "Erdos1082.erdos_1082.parts.i",
        "scope": "One CP41 binary word, n=18 and thirteen diameter endpoints",
        "audit_blob": expected, "word": word, "J": J, "mask": mask,
        "rank_intervals": row["ranks"], "path_expressions_crosschecked": 26,
        "counts": dict(counts), "survivors": survivors,
        "elapsed_seconds": time.monotonic() - start,
        "all_assignments_excluded": not survivors and not counts.get("unresolved", 0),
        "full_original_proved": False,
    }
    Path(sys.argv[1]).write_text(json.dumps(outcome, indent=2, sort_keys=True) + "\n")
    print(json.dumps(outcome), flush=True)

if __name__ == "__main__":
    main()
