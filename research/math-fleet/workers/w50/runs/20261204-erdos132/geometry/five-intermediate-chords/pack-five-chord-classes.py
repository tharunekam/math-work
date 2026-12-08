"""Pack complete groups of eight calibrated class receipts for a durable checkpoint."""
from pathlib import Path
from hashlib import sha256
import json,sys
def pack(root,block=8):
    out=root/'panels';out.mkdir(exist_ok=True)
    field=root/'calibrated'
    for p in sorted(root.glob('inventory-*.json')):
        d=json.loads(p.read_bytes());i=d['model']
        ids=[t['seed'] for t in d['classes'] if any(b['valid'] for b in t['branches'])]
        for first in range(0,len(ids),block):
            group=ids[first:first+block];file=out/f'{i}-{first}.json'
            if file.exists():continue
            if not all((field/f'{i}-{j}-grades.json').exists() for j in group):continue
            charts=[]
            for j in group:
                src=(field/f'{i}-{j}-support.json').read_bytes()
                gr=(field/f'{i}-{j}-grades.json').read_bytes()
                q=json.loads(src);g=json.loads(gr)
                assert q['seed']==g['seed']==j and q['model']==g['model']==i
                assert g['support_sha256']==sha256(src).hexdigest()
                assert [a['phase'] for a in q['phases']]==[a['phase'] for a in g['results']]
                charts.append(dict(seed=j,support=q,grade=g))
            data=dict(model=i,first=first,seeds=group,inventory_sha256=sha256(p.read_bytes()).hexdigest(),charts=charts)
            tmp=file.with_suffix('.writing');tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(file)
    return sorted(p.name for p in out.glob('*.json'))
if __name__=='__main__':print(json.dumps(pack(Path(sys.argv[1]))))
