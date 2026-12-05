"""Pack 87 fixed mathematical cases into eight balanced, content-authenticated source groups."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import json,sys
r=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
m=r/'case-manifest.json';rows=json.loads(m.read_bytes());jobs=[[] for _ in range(8)];weights=[0]*8
for v in sorted(rows,key=lambda t:(-t['independently_checked_nodes'],t['id'])):
 j=min(range(8),key=lambda i:(weights[i],i));jobs[j].append(v);weights[j]+=v['independently_checked_nodes']
p=[]
for k,items in enumerate(jobs):
 n=f'sources-{k}.zip';zpath=out/n
 with ZipFile(zpath,'w',ZIP_DEFLATED,compresslevel=9) as z:
  for c in sorted(items,key=lambda t:t['id']):
   i=c['id']
   for mod in c['modules']:
    v=(r/str(i)/(mod+'.lean')).read_bytes();assert c['source_files'][mod]==sha256(v).hexdigest();z.writestr(ZipInfo(f'{i}/{mod}.lean',(1980,1,1,0,0,0)),v,compress_type=ZIP_DEFLATED)
 p.append(dict(shard=k,ids=[t['id'] for t in items],modules=sum(len(t['modules']) for t in items),cuts=sum(t['cuts'] for t in items),nodes=weights[k],bytes=zpath.stat().st_size,file=n,sha256=sha256(zpath.read_bytes()).hexdigest()))
report=dict(target='Green14.W_3_17.R1.H1.R1.H4',case_ids=sorted(row['id'] for row in rows),shards=p,predecessor='3a6b65cf4a95af6ca10903bb4011d1ac63d0abd5',case_manifest_sha256=sha256(m.read_bytes()).hexdigest(),counts={'cases':len(rows),'nodes':sum(weights),'cuts':sum(s['cuts'] for s in p),'lean_modules':sum(s['modules'] for s in p)},scope='Generated and independently replayed original source trees. Each numerical cut is limited to 96 operations and height 18. Physical ordinary Lean receipts are separate and recorded per case.')
(out/'sources.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report['counts']),sum(s['bytes'] for s in p))
