"""Independently replay a complete sorted catalogue, retaining a digest for each checked block."""
from collections import Counter
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
from whole_halves import CATALOGUES,digest,run

def sweep(words, solver, dest, population, lanes):
    size, identity=CATALOGUES[population]
    assert digest(words)==identity and words.stat().st_size==8*size
    dest.mkdir(parents=True,exist_ok=True)
    counts=Counter()
    chain=[]
    for lane in range(lanes):
        label=f'{population}-{lane:02}'
        report=dest/f'summary-{label}.json'
        if not report.is_file():
            run(words,solver,dest,population,lane,lanes)
        r=json.loads(report.read_bytes())
        assert (r['population'],r['lanes'],r['lane'])==(population,lanes,lane)
        assert (r['first'],r['stop'])==(size*lane//lanes,size*(lane+1)//lanes)
        assert r['checked']==r['stop']-r['first'] and r['catalogue_sha256']==identity
        assert r['binary_sha256']==digest(solver)
        chain.append(r)
        for k in ('checked','nodes','leaves','bytes'):counts[k]+=r[k]
        # Each block has already been read back and hashed by the independent checker.
        # The hosted matrix retains the full archives. Here retain one physical block as a witness.
        if lane:
            (dest/f'physical-{label}.jsonl.gz').unlink(missing_ok=True)
        (dest/f'words-{label}.txt').unlink(missing_ok=True)
        (dest/f'cpp-{label}.json').unlink(missing_ok=True)
    assert counts['checked']==size
    source=Path(__file__).parent
    receipt=dict(origin='local independent replay',solver_source_commit='96c4cd78e53de1a6fa2c08d0c96743c92c16d934',population=population,suffix_cap=40-population,registered_bound=40,
                 catalogue_sha256=identity,counters=counts,compiler=subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
                 source_sha256={n:digest(source/n) for n in ('unit_solver.cpp','verify.py','whole_halves.py','local_census.py')},
                 lanes=chain,formal_replay='pending')
    (dest/'complete-local.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('complete',dict(counts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('words','solver','dest'):p.add_argument(k,type=Path)
    p.add_argument('--population',type=int,required=True,choices=CATALOGUES)
    p.add_argument('--lanes',type=int,required=True)
    a=p.parse_args()
    os.environ.pop('GITHUB_SHA', None)
    os.environ.pop('GITHUB_RUN_ID', None)
    sweep(a.words,a.solver,a.dest,a.population,a.lanes)
