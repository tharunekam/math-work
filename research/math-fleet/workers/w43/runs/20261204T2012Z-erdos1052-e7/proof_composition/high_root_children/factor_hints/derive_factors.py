"""Replace each extra Fermat rejection on this closed branch with a proper divisor."""
import base64
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys
from time import monotonic

root = Path(__file__).resolve().parent
source = root.parent/'eleven_after_seven'
generator = root.parents[2]/'generator'
sys.path.insert(0,str(generator))
import durable_sharp_v8_noslot as frozen
from sympy import factorint

text=(generator/'SevenArith.snapshot.lean').read_text()
def model():
    return frozen.Model('high',text,2**21,7,16,8,True,True,mersenne_odd_tail=True,reserved_none=True)
full=model()
cheap=model()
cheap.fermat=False
archive=source/'closed_traces.jsonl.gz.b64'
rows={}
for item in map(json.loads,gzip.decompress(base64.b64decode(archive.read_bytes())).splitlines()):
    if item['prime']==17:
        data=item['content'].encode()
        assert hashlib.sha256(data).hexdigest()==item['sha256']
        rows.update((r['id'],r) for r in map(json.loads,data.splitlines()))
assert len(rows)==3422
relevant=set()
tested=0
started=monotonic()
def visit(i,X):
    global tested
    row=rows[i];N,U,V=row['N'],row['U'],row['V']
    S,Z,O,c=full.params(X)
    for lo,hi in [(N,U),(U,V)]:
        for p in full.range_candidates(X,O,S,lo,hi):
            if 2*2187*p*Z>2188*(p+1)*S and p!=3 and p not in X:
                tested+=1
                relevant.add(p)
    for p,j in row['children']:
        visit(j,[p]+X)
visit(0,[17,11,7,5,23,137,547])
old={p:full.composite(p) for p in sorted(relevant)}
extra={p for p,result in old.items() if result and not cheap.composite(p)}
witnesses={}
for p in extra:
    f=min(map(int,factorint(p).keys()))
    assert 1<f<p and p%f==0
    witnesses[p]=f
def make_buckets(count):
    factors=[set() for _ in range(count)]
    for p,f in witnesses.items():factors[p%count].add(f)
    buckets=[math.prod(fs) for fs in factors]
    failure={}
    for p,expected in old.items():
        g=math.gcd(p,buckets[p%count])
        actual=cheap.composite(p) or 1<g<p
        if actual!=expected:failure[p]=witnesses.get(p,1)
    return buckets,failure
trials=[]
for count in [1,3,7,13,31,61,127,257,509]:
    bs,exception=make_buckets(count)
    trials.append({'count':count,'digit_bytes':sum(len(str(b)) for b in bs),'exceptions':len(exception),'max_bits':max(b.bit_length() for b in bs)})
# Choose the smallest transparent tree with zero exceptions.
count=next(x['count'] for x in trials if x['exceptions']==0)
buckets,_=make_buckets(count)
packed={str(p):f for p,f in sorted(witnesses.items())}
(root/'witnesses.json').write_text(json.dumps(packed,separators=(',',':'))+'\n')
digest=hashlib.sha256(json.dumps(sorted(old.items()),separators=(',',':')).encode()).hexdigest()
out={'closed_nodes':3422,'reached_composite_tests':tested,'unique_test_values':len(relevant),'cheap_rejections':sum(cheap.composite(p) for p in relevant),'extra_fermat_rejections':len(extra),'actual_primes_or_retained':len(relevant)-sum(old.values()),'max_bits':max(relevant).bit_length(),'selected_modulus':count,'bucket_products':buckets,'factor_min':min(witnesses.values()),'factor_max':max(witnesses.values()),'factor_witness_count':len(witnesses),'stable_decisions_sha256':digest,'trials':trials,'seconds':round(monotonic()-started,6),'input_archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'model_source_sha256':hashlib.sha256((generator/'durable_sharp_v8_noslot.py').read_bytes()).hexdigest()}
(root/'factor_comparison.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k not in ['bucket_products','trials']},flush=True)
print(trials,flush=True)
