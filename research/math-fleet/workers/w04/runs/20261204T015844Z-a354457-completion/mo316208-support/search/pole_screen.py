"""Require the exact residue, testing all subsets of long edges at a forced pole."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
from three_bridge import frozen_seed, pole_table


def test_pattern(row, seed):
    released = {tuple(e) for e in row['release']}
    fixed = [tuple(e) for e in seed['edges'] if tuple(e) not in released] + [tuple(e) for e in row['hh']]
    residue = pole_table(fixed)
    centers = [(u,1) for u in row['forward']]+[(u,-1)for u in row['reverse']]
    by_pole=[]
    for p, q in sorted(residue.items()):
        available=[(u,s) for u,s in centers if u!=p and abs(p-u).denominator==1]
        subsets=[]
        for n in range(1,len(available)+1):
            for sub in combinations(available,n):
                if sum((s/(2*(p-u)) for u,s in sub),Q()) == -q:
                    subsets.append([[u,s] for u,s in sub])
        by_pole.append({'p':str(p),'required':str(-q),'eligible_centers':len(available),'matching_subsets':subsets})
    return {'pattern':row,'forced_poles':by_pole,'all_initial_poles_have_cover':all(p['matching_subsets'] for p in by_pole)}


if __name__=='__main__':
    home=Path(__file__).resolve().parent;seed,_=frozen_seed()
    rows=[j for f in sorted((home/'three-release-shards').glob('*.jsonl')) for s in f.read_text().splitlines() if (j:=json.loads(s))['kind']=='moment_survivor']
    report=[test_pattern(row,seed) for row in rows]
    (home/'three-release-poles.json').write_text(json.dumps(report,indent=2)+'\n')
    for r in report:
        print(r['pattern']['source'], r['pattern']['sink'], [(p['p'],p['required']) for p in r['forced_poles'] if not p['matching_subsets']])
