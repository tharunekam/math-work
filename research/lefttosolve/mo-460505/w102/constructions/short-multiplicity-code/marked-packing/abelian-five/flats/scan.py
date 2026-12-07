"""Screen the remaining abelian regular equality types using certified missing-pivot hyperplanes."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import argparse
import json
import subprocess

def table(mods):
    def add(x,y):
        out=0;place=1
        for q in mods:
            out+=((x%q+y%q)%q)*place;x//=q;y//=q;place*=q
        return out
    return [[add(x,y) for y in range(32)] for x in range(32)]

def inputs(case,mods):
    add=table(mods)
    bases=case['coset_subgroups']+case['full_bases']
    raw=sorted({tuple(sorted(add[g][x] for x in orig)) for orig in bases for g in range(32)})
    assert len(raw)==72
    blocks=[sum(1<<x for x in b) for b in raw]
    pairs={tuple(pair) for row in raw for pair in combinations(row,2)};assert len(pairs)==432
    uncovered_triangles=sum(all(tuple(sorted(e)) not in pairs for e in combinations(t,2)) for t in combinations(range(32),3))
    return add,blocks,uncovered_triangles

def main():
    q=argparse.ArgumentParser();q.add_argument('catalogues',type=Path);q.add_argument('output',type=Path);q.add_argument('program',type=Path);a=q.parse_args()
    for spec,mods in [('16x2',[16,2]),('8x4',[8,4]),('4x4x2',[4,4,2])]:
        data=json.loads((a.catalogues/f'classes-{spec}.json').read_bytes())
        for case in data['classes']:
            idx=case['id'];add,blocks,tr=inputs(case,mods)
            inp=' '.join(str(x) for row in add for x in row)+'\n'+' '.join(map(str,blocks))+'\n'
            res=subprocess.run([a.program.resolve()],input=inp,text=True,check=True,capture_output=True)
            sets=list(map(int,res.stdout.split()))
            counts=[int(v.split('/')[0]) for v in res.stderr.split()[2:]]
            (a.output/f'{spec}-{idx}.txt').write_text(res.stdout)
            # For positive contributions each candidate contains at least six different
            # hosts. If two of those hosts are disjoint, their common hyperplane is unique.
            contrib=0
            for X in sets:
                n=X.bit_count()
                if n<14:continue
                present=[b for b in blocks if b&X==b]
                assert len(present)==n-8
                max_mult=1 if any(not (u&v) for u,v in combinations(present,2)) else 4
                images={sum(1<<add[g][x] for x in range(32) if X>>x&1) for g in range(32)}
                contrib+=len(images)*max_mult*(n-8)*(n-13)
            cubic_possible=any(q and (n-8)*(n-12)*(n-16)<0 for n,q in enumerate(counts,8))
            record={'group':spec,'class':idx,'sets':counts,'necessary_quadratic':648,'positive_quadratic_bound':contrib,
                    'uncovered_triangles':tr,'negative_cubic_possible':cubic_possible}
            # Even if a projected triple can be collinear its zero affine incidence can
            # only decrease the cubic moment, whose coefficient on the triple term is positive.
            record['ruled_out']=contrib<648 or not cubic_possible
            print(json.dumps(record),flush=True)
if __name__=='__main__':main()
