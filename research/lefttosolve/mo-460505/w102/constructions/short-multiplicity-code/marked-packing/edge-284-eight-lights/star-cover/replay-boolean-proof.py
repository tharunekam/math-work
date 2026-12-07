"""Replay all eleven RUP proofs without calling a SAT solver."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

a=argparse.ArgumentParser()
a.add_argument('--archive',type=Path,default=Path('boolean-control'))
args=a.parse_args()
here=Path.cwd()
meta=json.loads((args.archive/'index.json').read_bytes())
with tempfile.TemporaryDirectory() as temp:
    tmp=Path(temp)
    def run(command):
        return subprocess.run([str(x) for x in command],capture_output=True,text=True,check=True)
    run(['c++','-std=c++17','-O2','export-checked-quads.cpp','-o',tmp/'quads'])
    run(['c++','-std=c++17','-O2','-Wall','-Wextra','-Werror','verify-rup.cpp','-o',tmp/'rup'])
    table=tmp/'case20.tsv'
    run([tmp/'quads','all22.tsv',table,20,20,1046,1])
    quads=[[int(x) for x in s.split()[1:]] for s in table.read_text().splitlines()[:-1]]
    # This compulsory group is maximum 2 and physical mate 27. Coverage follows
    # from the 12-host saturation; it is outside all four double hosts of this maximum.
    roots=[j for j,(h,*mate) in enumerate(quads) if h==2 and 27 in mate]
    assert roots==[b['quad_id'] for b in meta['branches']] and len(roots)==11
    cnf=tmp/'input.cnf'; receipt=json.loads(run([sys.executable,'encode-star-cnf-strengthened.py',table,cnf]).stdout)
    assert receipt==meta['original_dimacs']
    totals=[0,0]
    for j,b in enumerate(meta['branches']):
        row=json.loads((args.archive/b['file']).read_bytes())
        payload=zlib.decompress(base64.b64decode(row['zlib_base64']));assert hashlib.sha256(payload).hexdigest()==b['sha256']
        assert b['unit_clause']==1+receipt['optional_points']+roots[j]
        proof=tmp/'split.lrat';proof.write_bytes(payload)
        stdout=run([tmp/'rup',cnf,b['unit_clause'],proof]).stdout.strip()
        assert stdout==b['verified'];words=stdout.replace(',','').split()
        totals[0]+=int(words[2]);totals[1]+=int(words[5])
        print(j,stdout)
    print('All 11 geometric alternatives exhausted:',*totals)
