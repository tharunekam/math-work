"""Test whether any 15-point restriction already contradicts the H2 hypotheses."""
from concurrent.futures import ThreadPoolExecutor
from functools import reduce
from hashlib import sha256
import json
from operator import or_
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cert"))
from geometric_cnf import instance

VARIABLES, ROWS = instance()
SUPPORT = [0] + [sum(1 << x for x in key[1 if key[0] == "color" else 2:]) for key in VARIABLES]
MASKS = [reduce(or_, (SUPPORT[abs(x)] for x in clause), 0) for _, clause in ROWS]


def check(vertex):
    rows = [clause for (_, clause), mask in zip(ROWS, MASKS) if not (mask >> vertex) & 1]
    cnf = ("p cnf %d %d\n" % (len(VARIABLES), len(rows)) +
           "".join(" ".join(map(str, c)) + " 0\n" for c in rows)).encode()
    result = subprocess.run([sys.argv[1], "-q"], input=cnf, capture_output=True, timeout=90)
    rec = {"omitted_vertex": vertex, "clauses": len(rows), "cnf_sha256": sha256(cnf).hexdigest()}
    if result.returncode == 10:
        values = {}
        for line in result.stdout.splitlines():
            if line.startswith(b"v "):
                for word in line[2:].split():
                    x = int(word)
                    if x:
                        values[abs(x)] = x > 0
        if not all(any(values.get(abs(x)) == (x > 0) for x in clause) for clause in rows):
            raise ValueError("incorrect satisfying assignment")
        bits = sum(1 << (x - 1) for x, value in values.items() if value)
        rec.update(result="satisfiable", model_bits_lsb_variable_one=hex(bits))
    elif result.returncode == 20:
        rec.update(result="solver_unsatisfiable")
    else:
        raise ValueError("unexpected solver exit " + str(result.returncode))
    return rec


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=2) as e:
        records = list(e.map(check, range(16)))
    dest = Path(sys.argv[2])
    dest.write_text(json.dumps({"points": 16, "variables": len(VARIABLES), "rows": records}, indent=2) + "\n")
    print({result: [r["omitted_vertex"] for r in records if r["result"] == result] for result in sorted({r["result"] for r in records})})
