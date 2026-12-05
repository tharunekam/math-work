"""Certify each remaining nine-vertex simplex, checkpointing cells separately."""
from multiprocessing import Pool
from pathlib import Path
import json, os
from refine_mix import refine
P=Path(__file__).parent
R=P/'refined'
V=json.loads((P/'router-certificate.json').read_text())
direct=json.loads((P/'interpolation-records.json').read_text())

def leaves(r):
    if 'children' in r:
        for t in r['children']:yield from leaves(t)
    else:yield r

def cell(j):
    p=R/f'{j}.json'
    if p.exists() and all('policies' in a for a in leaves(json.loads(p.read_text()))): return j,'existing'
    s=V['simplices'][j]; xs=[tuple(16*x for x in V['vertices_deci_thirds'][t]) for t in s]
    r=refine(xs,budget=40,seed=16000+j)
    tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(r,separators=(',',':')));tmp.replace(p)
    ll=list(leaves(r));return j,[sum('policies' in k for k in ll),len(ll)]

if __name__=='__main__':
    R.mkdir(exist_ok=True)
    if not (R/'31.json').exists(): (R/'31.json').write_bytes((P/'cell31-refinement.json').read_bytes())
    tasks=[j for j in range(190) if 'policies' not in direct.get(str(j),{})]
    with Pool(2) as pool:
        for z in pool.imap_unordered(cell,tasks): print(z,flush=True)
