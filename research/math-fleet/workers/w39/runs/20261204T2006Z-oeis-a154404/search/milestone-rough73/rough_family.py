"""Produce certificates for a complete residue system and report audited worst margins."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from rough_barrier import audit,build

def produce(args):
    n,m,r,p,directory=args
    dst=Path(directory)/f'residue-{r:03d}.json'
    if dst.exists():
        c=json.loads(dst.read_text())
        assert (c['nmin'],c['modulus'],c['residue'],c['prime_limit'])==(n,m,r,p)
    else:
        c=build(n,m,r,p,10**9)
        dst.write_text(json.dumps(c,separators=(',',':'))+'\n')
    return audit(c)

if __name__=='__main__':
    import sys
    n,m,p,jobs=map(int,sys.argv[1:5])
    d=Path(sys.argv[5]);d.mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        audits=list(pool.map(produce,((n,m,r,p,str(d)) for r in range(m))))
    summary={'nmin':n,'modulus':m,'prime_limit':p,'residue_count':len(audits),
             'minimum_distinct_rough_shifts':min(a['distinct_rough_shifts_lower_bound'] for a in audits),
             'minimum_margin':min(a['weight_margin'] for a in audits),'residues_below_1':[a['residue'] for a in audits if a['distinct_rough_shifts_lower_bound']<1],
             'bounds_in_residue_order':[a['distinct_rough_shifts_lower_bound'] for a in audits]}
    (d/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary))
