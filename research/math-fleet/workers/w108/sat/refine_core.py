"""Resolve a checked clause core and keep the smallest independently replayed result."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse,json,subprocess
from trim_lrat import main as replay


def trial(parent,folder,seed,binary):
    folder.mkdir(parents=True,exist_ok=True)
    rows=[json.loads(line) for line in (parent/'original_core.jsonl').read_text().splitlines()]
    with (folder/'clauses.jsonl').open('w') as f,(folder/'input.cnf').open('w') as g:
        print('p cnf',560,len(rows),file=g)
        for i,row in enumerate(rows,1):
            row['id']=i
            print(json.dumps(row,separators=(',',':')),file=f)
            print(*row['lits'],0,file=g)
    with (folder/'solver.log').open('w') as log:
        r=subprocess.run([str(binary),'--lrat','--no-binary','--seed='+str(seed),str(folder/'input.cnf'),str(folder/'proof.lrat')],stdout=log)
    assert r.returncode==20
    replay(folder)
    v=json.loads((folder/'verification.json').read_text())
    return v['retained_hints']+2*v['retained_derived'],folder


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('parent',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--cadical',default='cadical',help='CaDiCaL executable on PATH or an explicit path')
    args=p.parse_args()
    parent=args.parent
    for j in range(3):
        with ThreadPoolExecutor(3) as pool:
            tests=list(pool.map(lambda seed:trial(parent,args.out/f'r{j}-s{seed}',seed,args.cadical),[0,1,17]))
        _,parent=min(tests)
        print('best',parent,flush=True)
