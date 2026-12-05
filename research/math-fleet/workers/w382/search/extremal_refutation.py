"""Generate independently checked integer and resolution refutations of the two 24-point extrema."""
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from annotate_cnf import build,dimacs
from rup_resolution import convert

def run(n,k,masks,solver,checker,dest):
    tags,rows=build(n,k,masks);cnf=dimacs(tags,rows)
    dest.mkdir(parents=True,exist_ok=True);formula=dest/"clauses.cnf";formula.write_bytes(cnf)
    fd=os.memfd_create("exact-cardinality-lrat");tmp=Path(f"/proc/self/fd/{fd}")
    try:
        options=["--plain","--lrat","--no-binary","-q"]
        verdict=subprocess.run([solver,*options,formula,tmp],capture_output=True,pass_fds=(fd,))
        assert verdict.returncode==20 and b"s UNSATISFIABLE" in verdict.stdout
        tested=subprocess.run([checker,formula,tmp],capture_output=True,pass_fds=(fd,))
        assert tested.returncode==0 and b"VERIFIED" in tested.stdout.upper(),tested.stdout[-400:]
        with tmp.open("rb") as s:lrat_hash=sha256(s.read()).hexdigest()
        chains,report=convert(formula,tmp)
        raw=sha256();archive=dest/"resolution.jsonl.gz"
        with archive.open("wb") as f,gzip.GzipFile(fileobj=f,mode="wb",mtime=0,compresslevel=5) as g:
            for r in chains:
                line=(json.dumps(r,separators=(",",":"))+"\n").encode();raw.update(line);g.write(line)
        outcome=dict(width=n,minimum=k,excluded=masks,variables=len(tags),input_clauses=len(rows),formula_sha256=sha256(cnf).hexdigest(),
                     lrat_sha256=lrat_hash,lrat_bytes=os.fstat(fd).st_size,ordinary_resolution=report,chain_sha256=raw.hexdigest(),
                     compressed_sha256=sha256(archive.read_bytes()).hexdigest(),compressed_bytes=archive.stat().st_size,
                     solver_options=options,solver_stdout=verdict.stdout.decode(),solver_exit=verdict.returncode,
                     native_checker_exit=tested.returncode,native_checker_stdout=tested.stdout.decode(),kernel_status="pending")
        (dest/"receipt.json").write_text(json.dumps(outcome,indent=2)+"\n");print(json.dumps(outcome),flush=True)
    finally:os.close(fd)

if __name__=="__main__":
    run(45,24,[31804531573431,32608170874599],str(Path(sys.argv[1]).resolve()),str(Path(sys.argv[2]).resolve()),Path(sys.argv[3]))
