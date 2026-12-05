"""Extract red-only exclusions using just the two progression families."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from residual_rup import read_inputs, replay
from solve_shard import read_lrat


def probe(clauses, body, assumptions, budget, solver, cnf, proof):
    cnf.write_bytes(f"p cnf 278 {len(clauses)+len(assumptions)}\n".encode()+body+
                    "".join(f"{v} 0\n" for v in assumptions).encode())
    q=subprocess.run([solver,"--plain","--lrat","--no-binary","-q","-c",str(budget),str(cnf),str(proof)],
                     capture_output=True,text=True)
    if q.returncode in (0,10):
        return None
    if q.returncode!=20:
        raise ValueError((q.returncode,q.stderr))
    return read_lrat(clauses,assumptions,proof)


def main(root,out,solver):
    database,ledger,_=read_inputs(root/"inputs")
    m=len(database)-142
    geo=database[:m]
    assert all(len(c) in (3,17) for c in geo) and all(len(c)==2 for c in database[m:m+139])
    body="".join(" ".join(map(str,c))+" 0\n" for c in geo).encode()
    out.mkdir(exist_ok=True,parents=True)
    rows=[]
    for f in sorted((root/"certificates").glob("batch-???.json")):
        rows.extend(json.loads(f.read_bytes()))
    with tempfile.TemporaryDirectory() as tmp:
        cnf,proof=Path(tmp)/"geo.cnf",Path(tmp)/"geo.lrat"
        for row in rows:
            k=row["ledger_index"]
            positives=sorted(v for v in row["cube"] if v>0)
            trace=probe(geo,body,positives,1600,solver,cnf,proof)
            if trace is None:
                print(k,"stronger red-only guard unresolved at budget",flush=True)
                continue
            seed=positives.copy()
            for lit in positives:
                proposed=[v for v in seed if v!=lit]
                smaller=probe(geo,body,proposed,450,solver,cnf,proof)
                if smaller is not None:
                    seed,trace=proposed,smaller
            lifted=[[c,[h if h<=m else h+142 for h in hints]] for c,hints in trace]
            replay(database,seed,lifted)
            covered=[i for i,r in enumerate(ledger) if set(seed)<=set(r["cube"])]
            record={"seed":seed,"from_ledger_index":k,"original_family_clause_count":m,
                    "full_formula_clauses":len(database),"geometric_steps":trace,
                    "covered_frozen_guards":covered}
            raw=(json.dumps(record,separators=(",",":"))+"\n").encode()
            f=out/f"seed-{k:03d}.json.gz"
            f.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
            print(k,seed,"steps",len(trace),"ledger guards",len(covered),"trace",hashlib.sha256(raw).hexdigest(),flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
