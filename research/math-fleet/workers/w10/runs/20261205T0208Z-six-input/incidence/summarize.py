from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from math import isqrt,prod
import gzip,hashlib,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'signature/prerequisites'))
from follow import search

def follow_one(z):
    a,b,c,marks=z
    r=search((a,b,c),10**100,300000)
    assert r['status']=='completed'
    table=dict(r['marks'])
    assert [x for x in table if x<=160]==marks
    return r

if __name__=='__main__':
    raw=(here/'hits.jsonl').read_bytes()
    rs=[json.loads(l) for l in raw.splitlines()]
    assert {(r['a'],r['b']) for r in rs}=={(a,b) for a in range(10,36) for b in range(a+1,86)}
    assert len(rs)==1625
    h=Counter()
    models=[]
    for r in rs:
        h.update({int(k):v for k,v in r['hist'].items()})
        models.extend((r['a'],r['b'],c,marks) for c,marks in r['rich'])
    with ProcessPoolExecutor(max_workers=3) as ex:
        result=list(ex.map(follow_one,models))
    (here/'pell.json').write_text(json.dumps(result,indent=2)+'\n')
    z=gzip.compress(raw,mtime=0);(here/'hits.jsonl.gz').write_bytes(z)
    print('anchors',h,'pell',Counter(len(r['marks']) for r in result))
    receipt=dict(bounds={'a':[10,35],'b_max':85,'c':[24001,10**11],'anchors':[1,160]},systems=len(rs),marked_coefficients_by_number_of_anchors=h,incidences=sum(k*v for k,v in h.items()),three_or_more=len(models),followthrough='10^100',final_histogram=dict(Counter(len(r['marks']) for r in result)),norm_records=sum(r['norms'] for r in result),sha256=hashlib.sha256(raw).hexdigest(),gzip_sha256=hashlib.sha256(z).hexdigest())
    (here/'summary.json').write_text(json.dumps(receipt,indent=2)+'\n')
