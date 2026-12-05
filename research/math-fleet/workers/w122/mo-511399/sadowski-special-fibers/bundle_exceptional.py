"""Bundle independently reproducible all-height certificates for named census indices."""
from pathlib import Path
import base64,gzip,hashlib,json,sys
root=Path(__file__).resolve().parent
ids=list(map(int,sys.argv[2:]));assert ids==sorted(set(ids))
bundle={};counts=[];maximum=[0,None]
for i in ids:
    f=lambda name:json.loads((root/f'wide-{name}-{i}.json').read_bytes())
    r=f('independent-complete');pair=f('paired');assert r['index']==pair['index']==i
    check=root/f'wide-replay-{i}.json';replay=json.loads(check.read_bytes()) if check.exists() else None
    pairs=sum(c.get('pairs',0) for c in r['class_bounds'])
    assert len(r['class_bounds'])==pair['admissible']==r['allowed'] and len(r['marks'])==2
    if replay:assert pairs==replay['checked_orbit_pairs']
    for row in r['class_bounds']:
        for leg in row.get('legs',[]):
            if leg['unit_bits']>maximum[0]:maximum=[leg['unit_bits'],[i,leg['D']]]
    counts.append([i,r['abc'],r['allowed'],pairs,r['norm_candidates'],[x for x,y in r['marks']],bool(replay)])
    choices=[json.loads(p.read_bytes()) for p in sorted(root.glob(f'wide-long-class-{i}-*.json'))]
    bundle[str(i)]=dict(complete=r,paired=pair,long_choices=choices,replay=replay)
s=json.dumps(bundle,separators=(',',':')).encode()
tag=sys.argv[1]
gz=gzip.compress(s,mtime=0)
(root/f'{tag}.json.gz.b64').write_text(base64.b64encode(gz).decode()+'\n')
summary=dict(indices=ids,models=len(ids),admissible_classes=sum(x[2] for x in counts),orbit_pairs=sum(x[3] for x in counts),finite_norms=sum(x[4] for x in counts),independent_replays=sum(x[6] for x in counts),independently_replayed_pairs=sum(x[3] for x in counts if x[6]),largest_unit=maximum,rows=counts,gzip_sha256=hashlib.sha256(gz).hexdigest(),plain_sha256=hashlib.sha256(s).hexdigest())
(root/f'{tag}.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
print({k:v for k,v in summary.items() if k not in ['rows','indices']})
