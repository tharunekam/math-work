"""Translate height-unbounded fourth-hit rows back to the original rational coordinates of each marked input."""
import argparse
import gzip,hashlib,json
from fractions import Fraction as F
from pathlib import Path
from transpose_search import rational_square

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--report',type=Path,required=True);p.add_argument('--seeds',type=Path,nargs='+',required=True)
p.add_argument('--out',type=Path,required=True);a=p.parse_args()
files={f.name:f for f in a.seeds};data=json.loads(gzip.decompress(a.report.read_bytes()))
obs=[]
for origin in data['origins']:
    name=origin['seed_filename'];f=files[name];tables=json.loads(f.read_bytes());sha=hashlib.sha256(f.read_bytes()).hexdigest()
    assert len(tables)==len(origin['receipts'])
    for rec in origin['receipts']:
        assert rec['seeds_sha256']==sha; marks,roots,m=tables[rec['table']-1];K=F(*m['square_scale']);anchor=F(m['anchor'])
        fixed=list(map(F,m['original_five_labels']));known=list(map(F,m['original_four_offsets']))
        assert [int(K*(x+anchor)) for x in fixed]==[r*r for r in roots] and all(K*(x+anchor)==r*r for x,r in zip(fixed,roots))
        for n,d,hits in rec['additional_rows']:
            t=F(n,d)/K+anchor
            assert t not in known and hits==[i for i,v in enumerate(fixed) if rational_square(v+t)]
            obs.append(dict(seed_filename=name,table=rec['table'],labels=list(map(str,fixed)),known=list(map(str,known)),
                            extra=str(t),hits=[str(fixed[i]) for i in hits]))
out=dict(source_sha256=hashlib.sha256(a.report.read_bytes()).hexdigest(),observations=obs)
a.out.write_text(json.dumps(out,indent=2)+'\n');print(len(obs),'verified extra rows')
