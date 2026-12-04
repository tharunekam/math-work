"""Exact Boolean encoding of the claimed Green14 217-position lemma."""
from pathlib import Path
import hashlib
import json

N = 217
clauses = []
origins = []

def add(clause, origin):
    assert clause and all(1 <= abs(lit) <= N for lit in clause)
    clauses.append(clause)
    origins.append(origin)

for a in range(N):
    for d in range(1, N):
        if a + 2*d < N:
            add([-(a+t*d+1) for t in range(3)], {"kind": "no_red_3ap", "a": a, "d": d})

for a in range(N):
    for d in range(1, N):
        if a + 14*d < N:
            add([a+t*d+1 for t in range(15)], {"kind": "no_blue_15ap", "a": a, "d": d})

for i in [108, 112]:
    add([i+1], {"kind": "fixed_red", "index": i})
for i in [109, 110, 111]:
    add([-(i+1)], {"kind": "fixed_blue", "index": i})

for d in range(1, 109):
    add([-(217-2*d+1), -(217-d+1)], {"kind": "negated_endpoint_pair", "d": d})

out = Path(__file__).resolve().parent
cnf = "c Exact target: Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1\n"
cnf += "c Variable i+1 denotes r(i)=true, for 0<=i<217\n"
cnf += f"p cnf {N} {len(clauses)}\n"
cnf += "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
(out / "target.cnf").write_text(cnf)
(out / "clause-origins.json").write_text(json.dumps(origins, separators=(",", ":")) + "\n")
counts = {k: sum(o["kind"] == k for o in origins) for k in sorted({o["kind"] for o in origins})}
meta = {"target": "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1", "variables": N,
        "clauses": len(clauses), "counts": counts,
        "sha256": hashlib.sha256(cnf.encode()).hexdigest(),
        "variable_meaning": "positive variable i+1 means r(i)=true for index i in [0,216]",
        "scope": "Contradiction from the original hypotheses plus negation of the endpoint-pair conclusion",
        "kernel_verdict": None, "official_verdict": None}
(out / "target-meta.json").write_text(json.dumps(meta, indent=2) + "\n")
print(json.dumps(meta, indent=2))
