"""Reconstruct an alternative W108 refutation using IDs in the full geometric CNF."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from finite_case import generate
from trim_lrat import main as trim

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('manifest',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--cadical',default='cadical')
    args=p.parse_args()
    info=json.loads(args.manifest.read_text()); out=args.out
    out.mkdir(parents=True,exist_ok=True)
    rows=list(generate()); ids=info['input_ids_in_order']
    assert len(rows)==146335 and len(ids)==len(set(ids))
    with (out/'input.cnf').open('w') as cnf,(out/'clauses.jsonl').open('w') as metadata:
        print('p cnf',560,len(ids),file=cnf)
        for local,src in enumerate(ids,1):
            assert 1<=src<=len(rows)
            kind,points,lits=rows[src-1]
            print(*lits,0,file=cnf)
            print(json.dumps(dict(id=local,kind=kind,points=points,lits=lits),separators=(',',':')),file=metadata)
    assert digest(out/'input.cnf')==info['sha256']['input.cnf']
    with (out/'solver.log').open('w') as log:
        rc=subprocess.run([args.cadical,'--lrat','--no-binary','--seed='+str(info['seed']),
                           str(out/'input.cnf'),str(out/'proof.lrat')],stdout=log).returncode
    if rc!=20: raise RuntimeError(f'CaDiCaL returned {rc}')
    trim(out)
    for name,expected in info['sha256'].items():
        assert digest(out/name)==expected,name
    assert json.loads((out/'verification.json').read_text())==info['verification']

if __name__=='__main__':
    main()
