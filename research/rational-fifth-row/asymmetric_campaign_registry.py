"""Cross-check expanding core charts against the deeper-denominator pilot and publish a compact union per band."""
import argparse
from collections import defaultdict,Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from known_affine_grids import registry


def add(r,row,tag):
    marks,roots,_=row
    return r.add(tuple(sorted(roots)),[F(v)**2-roots[0]**2 for v in marks],tag,1)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--known',type=Path,nargs='+',required=True)
    p.add_argument('--campaign',type=Path,required=True)
    p.add_argument('--extensions',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    r=registry()
    for path in a.known:
        for j,z in enumerate(json.loads(path.read_bytes())):add(r,z,dict(source=path.name,index=j))
    base=len(r.grids);status=json.loads((a.campaign/'status.json').read_bytes());by_band=defaultdict(list);families=[]
    for b in status['batches']:
        name=b['name'];prefix=name.rsplit('-',1)[0];by_band[prefix].append(b)
    for band,batches in by_band.items():
        new=[];seen=0;tot=Counter();new_base=len(r.grids);direct=[]; core_seconds=0
        for b in batches:
            f=a.campaign/(b['name']+'.seeds.json')
            assert hashlib.sha256(f.read_bytes()).hexdigest()==b['new_seeds_sha256']
            for i,row in enumerate(json.loads(f.read_bytes())):
                seen+=1;n=len(r.grids);gid=add(r,row,dict(source=f.name,index=i))
                if gid==n:new.append(row)
            tot.update(b['totals']);core_seconds+=b['elapsed_seconds']
            q=a.extensions/(b['name']+'.receipt.json')
            if q.exists():direct.append(json.loads(q.read_bytes()))
        seed=a.out/(band+'.seeds.json');seed.write_text(json.dumps(new,indent=2)+'\n')
        families.append(dict(name=band,checked_cores=sum(b['completed'] for b in batches),
                  checked_chart_batches=len(batches),input_shapes=seen,baseline_classes=new_base,new_shapes=len(new),
                  overlap_with_earlier_merged_classes=seen-len(new),exact_native_counts=dict(tot),native_seconds=core_seconds,
                  direct_q_max=next((b['q_max'] for b in direct if 'q_max' in b),None),
                  direct_checked_batches=len(direct),direct_chart_candidate_pairs=sum(b.get('totals',{}).get('chart_candidate_pairs',0) for b in direct),
                  direct_charts=sum(b.get('totals',{}).get('charts',0) for b in direct),
                  direct_survivors=sum(b.get('totals',{}).get('residue_survivors',0) for b in direct),
                  direct_full_hits=sum(b.get('totals',{}).get('exact_hits',0) for b in direct),
                  merged_seed_sha256=hashlib.sha256(seed.read_bytes()).hexdigest()))
    result=dict(initial_classes=base,bands=families,all_classes=len(r.grids),witnesses=r.witnesses)
    (a.out/'registry.json').write_text(json.dumps(result,indent=2)+'\n')
    print('base',base,'current',len(r.grids),'witnesses',len(r.witnesses))
    if r.witnesses:print('FIVE',json.dumps(r.witnesses),flush=True)


if __name__=='__main__':main()
