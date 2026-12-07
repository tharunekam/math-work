"""Validate a global clause with upstream lrat-trim via explicit final negation units."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time
from check_original_positive import sha


def validate(source,proof,expected,out,checker):
    out.mkdir(parents=True,exist_ok=True)
    rec=json.loads(expected.read_bytes())
    if sha(source)!=rec["original_sha256"] or sha(proof)!=rec["proof_sha256"]:
        raise ValueError("different original source or positive proof")
    terminal=rec["final_derived_clause"];extra=len(terminal);n=21602
    cnf=out/"source-negated-target.cnf";shifted=out/"strict-unsat.lrat"
    cnf.write_bytes(f"p cnf 278 {n+extra}\n".encode()+source.read_bytes().split(b"\n",1)[1]+b"".join(f"{-x} 0\n".encode() for x in terminal))
    last=0
    with proof.open() as f,shifted.open("w") as drv:
        for line in f:
            parts=line.split();zero=parts.index("0");i=int(parts[0]);last=i+extra
            hs=[int(x) for x in parts[zero+1:-1]]
            updated=[h if h<=n else h+extra for h in hs]
            if any(n<h<=n+extra for h in updated):raise ValueError("new units used early")
            drv.write(" ".join([str(last),*parts[1:zero],"0",*map(str,updated),"0"])+"\n")
        drv.write(" ".join(map(str,[last+1,0,*range(n+1,n+extra+1),last,0]))+"\n")
    cmd=[str(checker),"--forward","--no-trim","--rup",str(cnf),str(shifted)]
    stamp=time.monotonic();r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/"upstream-check.log").write_bytes(r.stdout)
    if r.returncode!=20:raise ValueError((r.returncode,r.stdout[-1800:]))
    data=dict(command=cmd,exit=r.returncode,elapsed_seconds=round(time.monotonic()-stamp,3),
              lrat_trim_git="423194927df747528d5b7364806b5b77b2660c12",checker_sha256=sha(checker),
              original_input_sha256=sha(source),verified_unconditioned_positive_proof_sha256=sha(proof),
              final_consequence=terminal,shifted_proof_sha256=sha(shifted),augmented_input_sha256=sha(cnf),
              negation_unit_count=extra,uses_new_units_only_in_final_step=True,stdout=r.stdout.decode())
    (out/"upstream-check.json").write_text(json.dumps(data,indent=2)+"\n")
    print("EXTERNAL_STRICT_VALID",r.returncode,data["elapsed_seconds"],len(terminal),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser()
    for name in ("original","proof","receipt","out","binary"):a.add_argument(name,type=Path)
    v=a.parse_args();validate(v.original,v.proof,v.receipt,v.out,v.binary)
