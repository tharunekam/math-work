"""Bundle newly found independent points with their elliptic and quartic verification."""
from pathlib import Path
from math import prod
from fractions import Fraction
import json,gzip,base64,hashlib
from search_atlas import verify
from cover_classes import known_classes
root=Path(__file__).resolve().parent
records=[]
for i in [14637,14819,15039,15242,15666,16009]:
    load=lambda s:json.loads((root/f'wide-{s}-{i}.json').read_bytes())
    c=load('cover-found');z=load('recovered-global');r=json.loads((root/f'wide-recovery-cover-{i}.jsonl').read_bytes());abc=z['abc'];assert abc==c['abc']==r['abc']
    X,Y=[prod(abc)*Fraction(v) for v in verify(c['chart'],*c['chart_point'])];assert [str(X),str(Y)]==r['reduced'][-1]==c['point']
    order=known_classes(c['selmer']['roots'],[-1]+c['selmer']['primes'],r['reduced'])
    assert c['independent_size_after']==len(order)==2*c['independent_size_before']==2**(r['upper']+2)
    assert z['kummer']==z['rank']==r['upper'] and all(y*y==prod(1+x*a for a in abc) for x,y in z['marks'])
    pp=root/f'wide-independent-complete-{i}.json'
    if pp.exists():assert z['marks']==json.loads(pp.read_bytes())['marks']
    records.append(dict(index=i,chart=c,new_rank=r,all_inputs=z))
    print(i,abc,z['rank'],c['height'],c['chart_point'],z['marks'],flush=True)
s=json.dumps(records,separators=(',',':')).encode();b=gzip.compress(s,mtime=0)
(root/'six-new-generators.json.gz.b64').write_text(base64.b64encode(b).decode()+'\n')
print('SHA256',hashlib.sha256(b).hexdigest())
