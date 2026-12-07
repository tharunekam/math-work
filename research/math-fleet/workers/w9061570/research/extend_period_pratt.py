"""Extend existing exact prime certificates only after each new factor is verified."""
from pathlib import Path
from inverse_period_pratt import make,verify
from math import prod
import json,sys
src=Path(sys.argv[1]);out=Path(sys.argv[2]);pool={}
for p in [Path('inverse-period-pratt-01-40.json'),Path('inverse-period-pratt-41-68.json'),out]:
    if p.exists():pool.update({int(k):v for k,v in json.loads(p.read_text()).items()})
for raw in src.read_text().splitlines():
    row=json.loads(raw);fac={int(p):e for p,e in row['factorization'].items()}
    for p in fac:
        make(p,pool)
        out.write_text(json.dumps(pool,separators=(',',':'))+'\n')
    checked={2};data=json.loads(out.read_text())
    for p in fac:verify(p,data,checked)
    assert prod(p**e for p,e in fac.items())==10**row['period']-1
    print('verified period',row['period'],'certificates',len(checked),'pool',len(pool),flush=True)
