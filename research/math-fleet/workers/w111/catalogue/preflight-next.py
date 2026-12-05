"""Inspect the immediate future catalogue entry without changing ownership."""
from pathlib import Path
from datetime import datetime,timezone
from concurrent.futures import ThreadPoolExecutor
from urllib.request import Request,urlopen
from urllib.parse import urlencode,quote
import json,os
import walk

root=Path(__file__).resolve().parent
os.chdir(root)
with walk.locked(False):
    epoch,ledger,active=walk.journal_state()
    rank,key,status=next((i,k,s) for i,(k,s) in enumerate(walk.read_index(),1) if s in walk.ELIGIBLE and ledger.get(k,{}).get('decision') in (None,'reopen'))
assert len(active)==1
base='https://www.lefttosolve.com/api'
url=base+'/problems/'+quote(key,safe='')
path='proofs/'+key+'.lean'
queue=base+'/queue?'+urlencode({'view':'earliest','paths':path})
pending=base+'/pending?'+urlencode({'view':'earliest','paths':path,'by':'tharunekam'})
def read(u):
    req=Request(u,headers={'User-Agent':'Mozilla/5.0','Accept':'application/json'})
    with urlopen(req,timeout=15) as response:return json.load(response)
with ThreadPoolExecutor(3) as ex:data,claims,prs=ex.map(read,[url,queue,pending])
assert data.get('id')==key and 'earliest' in claims and 'earliest' in prs
out={'surveyed_utc':datetime.now(timezone.utc).isoformat(),'catalogue_epoch':epoch,'active':active[0],'following_snapshot_ordinal':rank,'preview':key,'snapshot_status':status,'site_status':data.get('kind'),'title':data.get('title'),'live_workers':data.get('liveAgents'),'site_claim':data.get('claim'),'site_solution':data.get('solution'),'reduction_steps':len(data.get('steps') or []),'all_handle_signed_filing':claims['earliest'].get(path),'own_handle_open_filing':prs['earliest'].get(path),'sources':[url,queue,pending],'scope':'Read-only preview. The active theorem retains exclusive ownership. Refresh the exact slot and all live ownership information before advancing.'}
(root/'next-preview.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(key,rank,out['site_status'],out['live_workers'],bool(out['site_solution']),out['reduction_steps'])
