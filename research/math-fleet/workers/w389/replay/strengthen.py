"""Recheck the shortened root trace against the exact H3 input."""
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from solve_case import PINS, TARGET, WORKER, solve

def metrics(text, bottom):
    inputs = set()
    references = 0
    rows = 0
    for line in text.splitlines():
        row = list(map(int, line.split()))
        pivot = row.index(0, 1)
        reasons = row[pivot+1:-1]
        inputs.update(v for v in reasons if v <= bottom)
        references += len(reasons)
        rows += 1
    return sorted(inputs), rows, references

def shorter(seed, ratio):
    solve.PINS=PINS
    solve.geometric_cnf.FIXED=PINS
    solve.VARS,solve.ROWS=solve.geometric_cnf.instance()
    old=WORKER/'cases'/'root'/seed
    result=json.loads((old/'receipt.json').read_bytes())
    dst=WORKER/'cases'/'root'/(seed+'v'+ratio)
    dst.mkdir(exist_ok=True)
    cnf=dst/'input.cnf'
    solve.dimacs(cnf,list(range(1,len(solve.VARS)+1)))
    sha=lambda data:hashlib.sha256(data).hexdigest()
    assert sha(cnf.read_bytes())==result['input_sha256']
    original=gzip.decompress((old/result['file']).read_bytes())
    assert sha(original)==result['lrat_sha256']
    (dst/'in.lrat').write_bytes(original)
    inputs,_,_=metrics(original.decode(),len(solve.ROWS))
    (dst/'ids').write_text(' '.join(map(str,inputs))+'\n')
    cmd=[str(WORKER/'vivify'),str(cnf),str(dst/'in.lrat'),str(dst/'raw.lrat'),str(dst/'ids'),ratio]
    with (dst/'strengthen.log').open('w') as out:
        subprocess.run(cmd,check=True,stdout=out,stderr=subprocess.STDOUT)
    clean=dst/'checked.lrat'
    solve.replay(cnf,dst/'raw.lrat',clean)
    data=clean.read_bytes()
    used,steps,hints=metrics(data.decode(),len(solve.ROWS))
    filename='certificate.lrat.gz'
    (dst/filename).write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
    result.update(parent_lrat_sha256=result['lrat_sha256'],lrat_sha256=sha(data), rup_steps=steps,hint_references=hints,input_rows_used=len(used),file=filename,transformation='independently replayed vivification',ratio=int(ratio))
    (dst/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(dst.name,steps,hints,flush=True)
if __name__=='__main__':
    shorter(*sys.argv[1:3])
