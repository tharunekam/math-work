"""Archive each completed 32-guard tranche with exact raw witnesses and SHA-checked receipts."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import argparse,gzip,json
def digest(s):return sha256(s).hexdigest()
def add(z,n,s):z.writestr(ZipInfo(n,(1980,1,1,0,0,0)),s,compress_type=ZIP_DEFLATED)
p=argparse.ArgumentParser()
for k in ['cases','roots','baseline','order','dest']:p.add_argument(k,type=Path)
a=p.parse_args();a.dest.mkdir(exist_ok=True,parents=True);r=a.roots.read_bytes();b=a.baseline.read_bytes();roots=json.loads(r);base=json.loads(b);order=list(map(int,a.order.read_text().split()))
assert len(roots)==len(base)==2191 and base.count(None)==616 and len(set(order))==len(order) and all(base[k] is not None for k in order)
h=digest(r);bd=digest(b);start=(0,len(order));blocks=[];proofs=[];unknown=[];total=0
for i in range(*start,32):
 group=order[i:i+32]; paths=[a.cases/(str(k)+'.json') for k in group]
 if not all(p.is_file() for p in paths):continue
 name='block-%03d.zip'%(i//32);path=a.dest/name;rows=[]
 with ZipFile(path,'w',compression=ZIP_DEFLATED,compresslevel=7) as z:
  for k,p in zip(group,paths):
   raw=p.read_bytes();m=json.loads(raw)
   assert m['id']==k and m['guard']==roots[k] and m['roster_sha256']==h and m['formula_sha256']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
   add(z,p.name,raw);q=dict(id=k,exit=m['exit'],receipt_sha256=digest(raw))
   if m['exit']==20:
    tape=a.cases/(str(k)+'.u16.gz');g=tape.read_bytes();s=gzip.decompress(g);assert digest(g)==m['gzip_sha256'] and digest(s)==m['raw_sha256'] and len(s)==2*m['checked']['nodes']
    q.update(raw_sha256=digest(s),gzip_sha256=digest(g),**m['checked']);add(z,tape.name,g);proofs.append(k);total+=m['checked']['nodes']
   elif m['exit']==0:unknown.append(k)
   else:raise ValueError(('Unexpected result',k,m))
   rows.append(q)
  add(z,'manifest.json',(json.dumps(dict(guards=rows,roots_sha256=h,preexisting_facts_sha256=bd),separators=(',',':'))+'\n').encode())
 blocks.append(dict(file=name,sha256=digest(path.read_bytes()),bytes=path.stat().st_size,assigned=group,checked=[x['id'] for x in rows if x['exit']==20]))
o=dict(total_assigned=len(order),completed=len(proofs)+len(unknown),new_checked=len(proofs),certified_ap_visits=total,prior_excluded=616,formula_sha256='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729',roots_sha256=h,prior_facts_sha256=bd,guaranteed_new_relative_to_archive=True,ordered_ids=order,all_checked_ids=sorted(proofs),time_limited_ids=sorted(unknown),blocks=blocks)
(a.dest/'index.json').write_text(json.dumps(o,indent=2)+'\n');print(len(blocks),len(proofs),len(unknown),total)
