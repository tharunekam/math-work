"""Search for a full 16-point coloring excluding each conclusion separately."""
from pathlib import Path
import json
import subprocess
import sys
from geometric_models import check_model

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cert"))
from geometric_cnf import instance


def search(solver, rows, nvars, omitted, excluded, forced):
    retained = [clause for key, clause in rows if key[0] != omitted]
    cnf = ("p cnf %d %d\n" % (nvars, len(retained)) +
           "".join(" ".join(map(str, c)) + " 0\n" for c in retained)).encode()
    r = subprocess.run([solver, "-q"], input=cnf, capture_output=True, timeout=180)
    if r.returncode == 20:
        return {"excluded_conclusion": excluded, "result": "solver_unsatisfiable"}
    if r.returncode != 10:
        raise ValueError("unexpected solver exit")
    vals = {abs(int(w)): int(w)>0 for ln in r.stdout.splitlines() if ln.startswith(b"v ")
            for w in ln[2:].split() if w != b"0"}
    if not all(any(vals.get(abs(x)) == (x > 0) for x in c) for c in retained):
        raise ValueError("assignment fails one of the retained clauses")
    bits = sum(1 << (x-1) for x, value in vals.items() if value)
    model = check_model(bits)
    if model["mono_false5_witness"] is None or model["joined_witnesses"][excluded] is not None or model["joined_witnesses"][forced] is None:
        raise ValueError("solver witness does not meet the full geometric hypotheses and exact intended alternative")
    return {"excluded_conclusion": excluded, "result": "satisfiable", "model_bits_lsb_variable_one": hex(bits),
            "geometry": model}


if __name__ == "__main__":
    vs, rs = instance()
    inputs = [("joined35", "4+4", "5+3"), ("joined44", "5+3", "4+4")]
    records = [search(sys.argv[1], rs, len(vs), *args) for args in inputs]
    Path(sys.argv[2]).write_text(json.dumps({"rows": records}, indent=2) + "\n")
    print([(r["excluded_conclusion"], r["result"]) for r in records])
