"""Independently check every suffix certificate in the size-23 family and archive inputs."""
import collections,gzip,hashlib,json,zipfile
from pathlib import Path
from refine_suffix import verify
from half_search import setup_rows
ROOT=Path(__file__).resolve().parent
def run():
 rows=setup_rows()
 masks=list(map(int,(ROOT/'size23-masks.txt').read_text().split()))
 assert len(masks)==len(set(masks))==2892
 easy=collections.Counter();seen=set();hard=set();verified=set();extra=collections.Counter()
 for line in gzip.open(ROOT/'size23-costs.jsonl.gz','rt'):
    c=json.loads(line);m=c['mask'];assert m in masks and m not in seen;seen.add(m)
    assert m.bit_count()==23 and m>>45==0
    for d in range(1,15):assert not m&(m>>d)&(m>>(2*d))&(m>>(3*d))
    den=c['denominator'];assert den>0
    column=[0]*45;cost=0
    for a,d,w,b,q in c['rows']:
        assert (w,b) in [(4,3),(12,8),(18,11),(24,14)]
        assert a>=0 and d>0 and q>0 and a+(w-1)*d<90
        terms=range(a,a+d*w,d);cost+=q*(b-sum(m>>i&1 for i in terms))
        for i in terms:
            if i>=45:column[i-45]+=q
    slack=sum(max(0,den-v) for v in column)
    assert cost==c['cost'] and slack==c['slack']
    assert cost+slack<(c['suffix_cap']+1)*den
    easy[c['suffix_cap']]+=1
    if c['suffix_cap']>17:hard.add(m)
    else:verified.add(m)
 assert set(masks)==seen
 for line in gzip.open(ROOT/'size23-refined.jsonl.gz','rt'):
    m,t=json.loads(line);assert m in hard and m not in verified
    stats=verify(t,m,17,rows);extra.update(stats);verified.add(m)
 assert verified==seen
 receipt={'prefix_width':45,'prefix_size':23,'enumerated_prefixes':len(masks),
     'cxx_enumeration':json.loads((ROOT/'size23-report.json').read_text()),
     'initial_suffix_caps':dict(easy),'replayed_hard_prefixes':len(hard),'refinement_replay':extra,
     'conclusion':'Every enumerated prefix forces at most 17 selected positions on its 45-position right neighbor. This enumeration and these duals were replayed in integer arithmetic; full Lean replay is not claimed.',
     'files':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in ['size23-masks.txt','size23-costs.jsonl.gz','size23-refined.jsonl.gz','size23-report.json','size23-refined.json']}}
 (ROOT/'family23-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 with zipfile.ZipFile(ROOT/'family23.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for p in [*receipt['files'],'family23-receipt.json']:z.writestr(p,(ROOT/p).read_bytes())
 print(json.dumps(receipt,default=dict)[:450])
if __name__=='__main__':run()
