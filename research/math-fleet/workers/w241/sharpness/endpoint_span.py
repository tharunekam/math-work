"""Check the optimal common-endpoint distance for the 16-point H2 case."""
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parent / "cert"), str(here)]
from geometric_cnf import instance
from geometric_models import check_model
from replay import replay

def source(span):
    variables, all_rows = instance()
    rows = [(key, c) for key, c in all_rows
            if key[0] not in {"joined35", "joined44"} or key[2] - key[1] <= span]
    text = f"p cnf {len(variables)} {len(rows)}\n" + "".join(
        " ".join(map(str, clause)) + " 0\n" for _, clause in rows)
    return text.encode(), rows

def witness(solver):
    raw, rows = source(11)
    run = subprocess.run([solver, "-q"], input=raw, capture_output=True, timeout=120)
    if run.returncode != 10:
        raise ValueError("expected a model")
    values = {abs(int(x)): int(x) > 0 for line in run.stdout.splitlines() if line.startswith(b"v ")
              for x in line[2:].split() if int(x)}
    if not all(any(values[abs(lit)] == (lit > 0) for lit in clause) for _, clause in rows):
        raise ValueError("inconsistent SAT assignment")
    bits = sum(1 << (number-1) for number, yes in values.items() if yes)
    geometry = check_model(bits)
    if geometry["mono_false5_witness"] is None:
        raise ValueError("the required monochromatic false 5-set is missing")
    triples = {t: bool((bits >> k) & 1) for k, t in enumerate(combinations(range(16), 3))}
    chains = {}
    for n in (3, 4, 5):
        for subset in combinations(range(16), n):
            signs = {triples[subset[i:i+3]] for i in range(n-2)}
            if len(signs) == 1:
                chains.setdefault((subset[0], subset[-1], n, signs.pop()), subset)
    endpoints = []
    for lo, hi in combinations(range(16), 2):
        for n, m in ((4,4), (5,3)):
            a, b = (lo,hi,n,False), (lo,hi,m,True)
            if a in chains and b in chains:
                endpoints.append({"lo":lo, "hi":hi, "false_chain":chains[a], "true_chain":chains[b]})
    minimum = min(pair["hi"] - pair["lo"] for pair in endpoints)
    if minimum != 12:
        raise ValueError(f"unexpected minimum span {minimum}")
    return {"color_bits_lsb_first":hex(bits & ((1 << len(triples))-1)), "geometry":geometry,
            "all_endpoint_and_size_pairs":endpoints, "minimum_span":minimum}

def refute(solver, checker, archive):
    raw, rows = source(12)
    fds = [os.memfd_create(n) for n in ["span.cnf", "raw.lrat", "checked.lrat"]]
    cnf, raw_proof, proof = [Path(f"/proc/self/fd/{fd}") for fd in fds]
    try:
        cnf.write_bytes(raw)
        options = ["--plain","--stabilizeonly","--no-chrono","--no-binary","--lrat","--seed=0"]
        result = subprocess.run([solver, *options, cnf, raw_proof], stdout=subprocess.DEVNULL,
                                pass_fds=fds, timeout=240)
        if result.returncode != 20:
            raise ValueError("expected a refutation")
        replay(cnf, raw_proof, proof)
        checked = subprocess.run([checker, cnf, proof], capture_output=True, pass_fds=fds, timeout=240)
        if checked.returncode or b"c VERIFIED" not in checked.stdout:
            raise ValueError("independent LRAT check failed")
        data = proof.read_bytes()
        proof_digest = hashlib.sha256(data).hexdigest()
        used = set()
        for line in data.splitlines():
            words = list(map(int, line.split()))
            used.update(i for i in words[words.index(0)+1:-1] if 1 <= i <= len(rows))
        endpoints = [list(rows[i-1][0]) for i in sorted(used) if rows[i-1][0][0] in {"joined35","joined44"}]
        if archive is not None:
            with Path(archive).open("wb") as file:
                with gzip.GzipFile(filename="", mode="wb", fileobj=file, mtime=0) as out:
                    out.write(data)
        return {"span":12,"input_clauses":len(rows),"input_sha256":hashlib.sha256(raw).hexdigest(),
                "solver_options":options,"solver_exit":result.returncode,"checker_exit":checked.returncode,
                "checker_stdout":checked.stdout.decode(),"certificate_sha256":proof_digest,
                "learned_clauses":data.count(b"\n"),"used_endpoint_rules":endpoints}
    finally:
        for fd in fds:
            os.close(fd)

if __name__ == "__main__":
    solver, checker = sys.argv[1:3]
    report = {"lower_bound":witness(solver),"upper_bound":refute(solver, checker, sys.argv[3] if len(sys.argv)>3 else None)}
    print(json.dumps(report, separators=(",",":")))
