"""Check whether irregular cross-network splices open untested fixed square complements."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
from atlas_residual import enumerate_residuals,mask_of,solve_inventory
from atlas_residual_splice import new_atlas
from atlas_residual_virtual import virtual_atlas
from balance import check_box
from lift import exact_cover


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ('atlas','solver','geometry','prior','out'):p.add_argument('--'+opt,required=True)
    p.add_argument('--limit',type=int,default=64);p.add_argument('--splice-side',type=int,default=160)
    p.add_argument('--budget',type=int,default=5000000)
    a=p.parse_args();out=Path(a.out);out.mkdir(exist_ok=True,parents=True)
    atlas,scope=virtual_atlas(a.atlas,a.limit,125,a.solver,2)
    # Join basic source networks and modest repaired networks. Larger anchor
    # inventories stay in the full union for the subsequent exact covers.
    base={m:v for m,v in atlas.items() if m.bit_count()<=18}
    scope['splice_sources']=len(base)
    scope['irregular_splices']=new_atlas(base,a.limit,a.splice_side)
    gained={m:v for m,v in base.items() if m not in atlas}
    scope['additional_inventories']=len(gained)
    atlas.update(gained);del base
    with gzip.open(out/'new-squares.jsonl.gz','wt') as f:
        for m,(side,g) in gained.items(): print(json.dumps([str(m),side,g],separators=(',',':')),file=f)
    scope['direct_complete']=[]
    for n in range(39,a.limit+1):
        if n%4==1: continue
        selected,nodes,capped=exact_cover(atlas,n,100000)
        scope['direct_complete'].append(dict(n=n,nodes=nodes,capped=capped))
        if selected:
            boards=[atlas[m] for m in selected]
            assert len(boards)>=2 and sorted(t[0] for _,g in boards for t in g)==list(range(1,n+1))
            for side,g in boards:check_box(side,side,g)
            witness=dict(n=n,squares=boards)
            (out/'witness.json').write_text(json.dumps(witness,indent=2)+'\n')
            print(json.dumps(witness),flush=True);return
    old=json.loads(Path(__file__).with_name('residual-and-network-results.json').read_text())
    skip={(z['n'],mask_of(z['residual'])) for r in old['residual_geometry']['results'] for z in r['cases']}
    for f in Path(a.prior).rglob('geometry.jsonl'):
        for line in f.read_text().splitlines():
            q=json.loads(line);skip.add((q['n'],mask_of(q['residual'])))
    cases,levels=enumerate_residuals(atlas,39,a.limit,24,5,skip)
    scope.update(previously_tried=len(skip),remaining_cases=len(cases),cliques=dict(levels))
    (out/'scope.json').write_text(json.dumps(scope,indent=2)+'\n')
    print(json.dumps(scope),flush=True)
    counts=Counter();nodes=0
    with ThreadPoolExecutor(max_workers=2) as pool,(out/'geometry.jsonl').open('w') as writer:
        for event in pool.map(lambda c:solve_inventory(a.geometry,atlas,c,a.budget),cases.items()):
            print(json.dumps(event),file=writer,flush=True)
            counts[event['status']]+=1;nodes+=event['nodes']
            if event['status']=='WITNESS':
                (out/'witness.json').write_text(json.dumps(event,indent=2)+'\n')
                print(json.dumps(event),flush=True);break
    print(json.dumps(dict(outcomes=dict(counts),nodes=nodes)),flush=True)

if __name__=='__main__':main()
