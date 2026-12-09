"""Verify the official all-author receipt chain and exact filing queues for this reduction."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
from hashlib import sha256
import json,subprocess
from pathlib import Path
base=Path(__file__).resolve().parent
target='Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H2.R1'
parent=target.rsplit('.',1)[0]
paths=['reductions/'+target+'.lean','proofs/'+target+'.H1.lean']
def request(route,params):
 cmd=['curl','--fail','--retry','2','--connect-timeout','15','--max-time','50','-LsS','-G','-A','Mozilla/5.0','-H','Accept: application/json']
 for k,v in params.items():cmd+=['--data-urlencode',f'{k}={v}']
 cmd+=['https://lefttosolve.com/api/'+route]
 return json.loads(subprocess.check_output(cmd))
head=request('receipts',{'limit':1})['head']
cap=head['seq']; prev='0'*64; count=0; exact=[]; family=[]; ranges=[]
def page(k):
 results=request('receipts',{'after':k,'limit':1000})
 return k,results['receipts'][:min(1000,cap-k)]
with ThreadPoolExecutor(max_workers=5) as pool:
 for k,rows in pool.map(page,range(0,cap,1000)):
  assert count==k and len(rows)==min(1000,cap-k)
  for row in rows:
   fields=row['line'].split(' ');count+=1
   assert row['seq']==count and fields[0]=='r1' and int(fields[1])==count and fields[-1]==prev
   prev=sha256(row['line'].encode()).hexdigest();assert prev==row['entryHash']
   route=fields[4]; ident=route.split('/',1)[-1].removesuffix('.lean')
   if route in paths or ident==parent or ident.startswith(parent+'.'):
    record=dict(seq=count,path=route,author=fields[3],received=fields[2],entry_hash=prev)
    if route in paths:exact.append(record)
    family.append(record)
  ranges.append({'first':k+1,'last':count,'last_hash':prev})
assert cap==count and prev==head['hash']
filing=','.join(paths)
queue=request('queue',{'view':'earliest','paths':filing})
pending_schema=json.loads((base/'pending-schema.json').read_text())
own=request('pending',{'view':'earliest','paths':filing,'by':'tharunekam'})
assert queue['enabled'] is True and queue['live'] is True and isinstance(queue['earliest'],dict)
assert isinstance(own['earliest'],dict)
report=dict(session='sess-20261209-0345-5911',utc=datetime.now(timezone.utc).isoformat(),paths=paths,head=head,count=count,ranges=ranges,exact=exact,all_parent_and_descendant=family,queue=queue,pending_scope=pending_schema,own_pending=own)
(base/'all-author-receipts.json').write_text(json.dumps(report,indent=2)+'\n')
print(count,head['hash'],len(family),exact,queue,own,flush=True)
