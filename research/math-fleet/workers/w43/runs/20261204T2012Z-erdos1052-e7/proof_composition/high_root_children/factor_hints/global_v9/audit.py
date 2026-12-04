"""Audit factor-only decisions on every closed node of the frozen 100,000-node High run."""
from collections import Counter
import gzip,hashlib,json,math,sys,tarfile
from pathlib import Path
from time import monotonic
from sympy import factorint
root=Path(__file__).resolve().parent
gen=root.parents[3]/'generator'
sys.path.insert(0,str(gen))
from durable_sharp_v9_residue import Model
from sharp_model_base import eval_hint
sha=lambda b:hashlib.sha256(b).hexdigest()
start=monotonic()
archive=gen/'v9_high_100000.tar.gz'
mf=json.loads((gen/'v9_100000.manifest.json').read_text())
assert sha(archive.read_bytes())=={f['path']:f['sha256'] for f in mf['durable_files']}['generator/'+archive.name]
expected={f['path']:f['sha256'] for f in mf['archive_members']}
rows={};cp=None
with tarfile.open(archive,'r:gz') as tar:
    for member in tar:
        if not (member.name.endswith('/checkpoint.json') or '/chunks/sealed' in member.name):continue
        content=tar.extractfile(member).read();assert sha(content)==expected[member.name]
        if member.name.endswith('/checkpoint.json'):cp=json.loads(content)
        else:
            for v in map(json.loads,content.splitlines()):
                assert v['id'] not in rows
                rows[v['id']]=v
assert len(rows)==cp['closed_nodes']==99977
pending={f['id']:f for f in cp['frames']}
model=Model('high',(gen/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,True,True,mersenne_odd_tail=True,mersenne_window=True,reserved_none=True,residue_modulus=1155)
calls=Counter();child_checks=0
for rid in sorted(rows):
    c=rows[rid];node=c;X=[]
    while node['parent'] is not None:
        X.append(node['incoming_prime']);parent=node['parent']
        node=rows[parent] if parent in rows else pending[parent]
    X += [23,137,547]
    S,Z,O,_=model.params(X);N,U,V=c['N'],c['U'],c['V']
    children=[]
    for lo,hi in [(N,U),(U,V)]:
        for p in model.range_candidates(X,O,S,lo,hi):
            if 2*2187*p*Z>2188*(p+1)*S and p!=3 and p not in X:
                calls[p]+=1
                if lo==N and hi==U and not model.composite(p):children.append(p)
    assert children==[p for p,_ in c['children']],rid
    child_checks+=1
decision={p:model.composite(p) for p in calls}
factors={};extra={}
for p,b in sorted(decision.items()):
    if not b:continue
    g=math.gcd(p,model.primorial)
    h=math.gcd(p,eval_hint(model.hints,p%257)) if g==1 else g
    d=eval_hint(model.retry,p) if h==p else h
    cheap=1<d<p and p%d==0
    f=min(map(int,factorint(d if cheap else p).keys()))
    assert 1<f<p and p%f==0
    factors[p]=f
    if not cheap:extra[p]=f
def buckets(pairs,k):
    by=[set() for _ in range(k)]
    for p,v in pairs.items():by[p%k].add(v)
    return [math.prod(s) for s in by]
def gcd(p,bs):return math.gcd(p,bs[p%len(bs)])
variants=[]
for n,k in [(23,7),(31,13),(61,31),(127,31),(257,31),(509,61)]:
    first=buckets(factors,n);residual={p:f for p,f in factors.items() if gcd(p,first)==p}
    second=buckets(residual,k);fallback={p:f for p,f in residual.items() if not 1<gcd(p,second)<p}
    # A sparse exact-key fallback needs no primality assumption.
    errors=0;second_calls=0
    for p,b in decision.items():
        d=gcd(p,first)
        if d==p:
            second_calls+=calls[p]
            d=gcd(p,second)
            if d==p:d=fallback.get(p,1)
        errors+=int((1<d<p and p%d==0)!=b)
    digits=sum(len(str(v)) for v in first+second)+sum(len(str(p))+len(str(v)) for p,v in fallback.items())
    variants.append({'first_modulus':n,'second_modulus':k,'digits':digits,'first_max_bits':max(v.bit_length() for v in first),'second_calls':second_calls,'fallback_count':len(fallback),'errors':errors,'first':first,'second':second,'fallback':fallback})
score=lambda z:z['digits']+18*(z['first_modulus']+z['second_modulus'])+40*z['fallback_count']+2*z['first_max_bits']
best=min((v for v in variants if v['errors']==0),key=score)
omit={'first','second','fallback'}
meta={k:v for k,v in best.items() if k not in omit}
(root/'compact_tables.json').write_text(json.dumps({k:best[k] for k in ['first','second','fallback']},separators=(',',':'))+'\n')
summary={'status':'ALL_ARCHIVED_CANDIDATE_DECISIONS_REPLAY','input_archive_sha256':sha(archive.read_bytes()),'closed_rows':child_checks,'reached_calls':sum(calls.values()),'unique_values':len(decision),'max_bits':max(decision).bit_length(),'old_unique_rejections':sum(decision.values()),'old_extra_fermat':len(extra),'old_retained':len(decision)-sum(decision.values()),'ordered_children_equal_all_rows':True,'decision_sha256':sha(json.dumps(sorted(decision.items()),separators=(',',':')).encode()),'best':meta,'variants':[{k:v for k,v in z.items() if k not in omit} for z in variants],'tables_sha256':sha((root/'compact_tables.json').read_bytes()),'driver_sha256':sha(Path(__file__).read_bytes()),'elapsed_seconds':round(monotonic()-start,6),'kernel_checked':False}
(root/'comparison.json').write_text(json.dumps(summary,indent=2)+'\n')
print({k:v for k,v in summary.items() if k!='variants'},flush=True)
