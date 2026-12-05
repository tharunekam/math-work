"""Independent integer coefficient enumeration and GMP confirmation in the small-input window."""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys

here=Path(__file__).resolve().parent
cap=int(sys.argv[1])
rows={}
with gzip.open(here/'models.jsonl.gz','rt') as stream:
    for line in stream:
        item=json.loads(line)
        key=tuple(item['abc'])
        assert key not in rows and item['status']=='completed' and int(item['bound'])==10**100
        rows[key]=item
models=[]
for a in range(1,cap+1):
    for b in range(a+1,2*a):
        c,r=divmod(a*b,2*a-b)
        if r==0 and gcd(a,gcd(b,c))==1:
            assert b<c
            models.append((a,b,c))
assert set(models)==rows.keys()
cpp=here.parent/'published-j-origins/replay_marks.cpp'
with TemporaryDirectory(dir=here) as temp:
    program=Path(temp)/'check'
    subprocess.run(['g++','-O2','-std=c++17',str(cpp),'-lgmpxx','-lgmp','-o',str(program)],check=True)
    run=subprocess.run([str(program)],input=''.join(f'{a} {b} {c}\n' for a,b,c in models),text=True,capture_output=True,check=True)
    assert len(run.stdout.splitlines())==len(models)
    out=[]
    for key,line in zip(models,run.stdout.splitlines()):
        a,b,c,*xs=map(int,line.split())
        assert (a,b,c)==key and xs==[x for x,_ in rows[key]['marks'] if x<=32768]
        out.append(line)
    (here/'small-replay.tsv.gz').write_bytes(gzip.compress(('\n'.join(out)+'\n').encode(),mtime=0))
hist=Counter(len(r['marks']) for r in rows.values())
print(json.dumps(dict(status='completed',maximum_smallest_primitive_slope=cap,
    total_models=len(rows),two_independent_model_enumerations_agree=True,bound='10^100',histogram=dict(hist),
    independent_GMP_small_window=32768,independent_GMP_model_inputs=len(rows)*32768,
    source_replay_sha256=sha256(cpp.read_bytes()).hexdigest(),
    six=[r for r in rows.values() if len(r['marks'])>=6],
    one_or_more=[{'abc':r['abc'],'marks':r['marks']} for r in rows.values() if r['marks']]),indent=2))
