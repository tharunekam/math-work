"""Audit the named difficult rank cases and assemble a disjoint prefix census."""
import base64,gzip,hashlib,json
from math import prod
from pathlib import Path
root=Path(__file__).resolve().parent
read=lambda p:json.loads((root/p).read_bytes())
original=read('first-twenty-pell.json')['indices']
later=read('wide-new-gaps.json')
ids=sorted(original+[10589]+later);assert len(ids)==len(set(ids))==41
out=[];more={};summaries=[]
for idx in ids:
    prefix=lambda k:root/f'wide-{k}-{idx}.json'
    p=prefix('independent-complete');e=prefix('recovered-global');cert={};comparison=[]
    if p.is_file():
        pp=read(p);cert['paired_pell']=pp;cert['selection']=read(prefix('paired'));comparison.append(pp['marks'])
        cert['long_choices']=[read(f) for f in sorted(root.glob(f'wide-long-class-{idx}-*.json'))]
        if prefix('replay').is_file():cert['independent_orbit_replay']=read(prefix('replay'))
    if e.is_file():
        ep=read(e);cert['lattice']=ep;cert['quartic']=read(prefix('cover-found'));cert['enlarged_rank']=read(f'wide-recovery-cover-{idx}.jsonl');comparison.append(ep['marks'])
    assert comparison and len(comparison[0])==2 and all(x==comparison[0] for x in comparison)
    abc=pp['abc'] if p.is_file() else ep['abc'];assert all(y>0 and y*y==prod(1+x*a for a in abc) for x,y in comparison[0])
    out.append(dict(index=idx,abc=abc,marks=comparison[0],quartic=e.is_file(),paired=p.is_file(),pair_replay=prefix('replay').is_file()))
    if idx in later:more[idx]=cert
for part in range(2):
    sub={k:more[k] for k in later[part*10:part*10+10]}
    s=json.dumps(sub,separators=(',',':')).encode();b=gzip.compress(s,mtime=0)
    name=f'second-twenty-{part}.json.gz.b64';(root/name).write_text(base64.b64encode(b).decode()+'\n');summaries.append([name,hashlib.sha256(b).hexdigest()])
prefix=read('wide-audit-7200.json');byid={r['index']:r for r in out}
for idx,abc,*_ in prefix['unfinished']:assert byid[idx]['abc']==abc and len(byid[idx]['marks'])==2
t={k:int(z) for k,z in prefix['mark_counts'].items()};t['2']+=len(prefix['unfinished']);assert sum(t.values())==7200
S=dict(exception_models=len(out),paired=sum(r['paired'] for r in out),generators=sum(r['quartic'] for r in out),both=sum(r['paired'] and r['quartic'] for r in out),two_inputs_on_all=True,prefix_total=7200,prefix_counts=t,prefix_record=prefix['revision'],packet_digests=summaries,models=out)
(root/'forty-one-exceptions.json').write_text(json.dumps(S,separators=(',',':'))+'\n')
print({k:v for k,v in S.items() if k!='models'})
