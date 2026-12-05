from collections import Counter
from pathlib import Path
from math import isqrt,prod
import hashlib,gzip,json

p=Path(__file__).resolve().parent
digests={}
for name in ['inverse-12.json','large-marks.tsv','large-pell.jsonl']:
    raw=(p/name).read_bytes()
    zipped=gzip.compress(raw,mtime=0)
    (p/(name+'.gz')).write_bytes(zipped)
    digests[name]={'raw_sha256':hashlib.sha256(raw).hexdigest(),'gzip_sha256':hashlib.sha256(zipped).hexdigest()}
rows=[json.loads(l) for l in (p/'large-pell.jsonl').read_text().splitlines()]
direct={tuple(r[:3]):r[3:] for r in (list(map(int,l.split())) for l in (p/'large-marks.tsv').read_text().splitlines())}
assert len(rows)==len(direct)==len({tuple(r['abc']) for r in rows})==2644
assert all(r['status']=='completed' for r in rows)
for r in rows:
    assert direct[tuple(r['abc'])]==[x for x in r['marks'] if x<=10**6]
    for n in r['marks']:
        y2=prod(a*n+1 for a in r['abc']); assert isqrt(y2)**2==y2
res=dict(a=[2,9],b_max=60,c=[24001,10**12],anchors=[1,12],triples=len(rows),direct_bound=10**6,direct_hist=dict(Counter(map(len,direct.values()))),pell_bound='10^60',status=dict(Counter(r['status'] for r in rows)),pell_hist=dict(Counter(len(r['marks']) for r in rows)),rich=[{'abc':r['abc'],'marks':r['marks']} for r in rows if len(r['marks'])>=4],positive_marks=sum(len(r['marks']) for r in rows),norm_records=sum(r['norms'] for r in rows),additional_marks_above_one_million=sum(sum(x>10**6 for x in r['marks']) for r in rows),digests=digests)
(p/'summary.json').write_text(json.dumps(res,indent=2)+'\n')
print({k:v for k,v in res.items() if k not in ('rich','digests')})
