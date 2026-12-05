"""Check the all-height descent base list, independent class outputs and numerical controls."""
import json
import math
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parent
seeds=[]
for s in range(1,1042):
    u=math.isqrt(33*s*s-32)
    if u*u==33*s*s-32 and u%33==23 and u>23:
        seeds.append(((u-23)//33,s))
assert seeds == [(4,27),(47,274)]
assert 33*1042**2>32*1057**2
assert (33*184**2-1056**2)*1042**2>32*184**2
for t,s in seeds:
    data=json.loads((ROOT/f'seed-{t}.json').read_text())
    assert data['seed']==[t,s]
    periods=data['primes_and_prefix_survivor_counts']
    args=[sys.argv[1],str(data['x_limit']),str(data['common_period']),
          str(t),str(1057*t+184*s+736)]
    primes='\n'.join(str(row[0]) for row in periods)+'\n'
    r=subprocess.run(args,input=primes,text=True,capture_output=True,check=True)
    found=sorted(tuple(map(int,line.split())) for line in r.stdout.splitlines())
    expected=sorted((x,k) for x,indices in data['surviving'] for k in indices)
    assert found==expected
    assert len(found)==len(set(found))
    assert all(hit['known'] for hit in data['direct_hits'])
    assert sorted((r['x'],r['index']) for r in data['direct_hits'])==expected
    print(f'seed ({t},{s}): {len(periods)} primes; {len(expected)} surviving input-index pairs; transpose replay passed')
print('Descent cutoffs and both seeds checked.')
