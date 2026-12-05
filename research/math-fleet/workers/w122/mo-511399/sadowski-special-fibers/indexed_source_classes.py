from itertools import combinations
from pathlib import Path
import json,sys
from orbit_sieve import sieve_legs
from indexed_norm import indexed_records
from verify_orbit_sieve import replay
root=Path(__file__).resolve().parent
t=100831;cfg=json.loads((root/f'fiber-regulator-{t}.json').read_bytes())
for j in map(int,sys.argv[1:]):
    est,D,a,b=min(leg for leg in cfg['legs'][j] if leg[0] is not None)
    ref=root/f'orbit-source-{t}-{j}.json'
    if ref.exists():
        r=json.loads(ref.read_bytes());seeds=replay(r,True,indexed_records)
    else:
        r=sieve_legs(cfg['abc'],cfg['classes'][j],(est,D,a,b),450,indexed_records)
        seeds=replay(r,True,indexed_records)
    f=root/f'indexed-class-{t}-{j}.json'
    f.write_text(json.dumps(dict(result=r,remaining=len(seeds)),separators=(',',':'))+'\n')
    print('INDEXED',j,r['seeds'],r['surviving'],flush=True)
