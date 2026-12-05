"""Capture live exact-path priority, keeping the nine owner receipts separately bound."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import json,time
from urllib.parse import urlencode
from urllib.request import Request,urlopen

base=Path(__file__).resolve().parent
records=json.loads((base/'baseline-1032.json').read_bytes())['records']
paths=sorted({s['path'] for r in records for s in [r,r.get('prerequisite')] if s})
def priority(arg):
    service, block = arg
    query={'view':'earliest','paths':','.join(block),'t':str(int(time.time()))}
    if service=='pending':query['by']='tharunekam'
    url='https://lefttosolve.com/api/'+service+'?'+urlencode(query)
    for i in range(3):
        try:
            d=json.load(urlopen(Request(url,headers={'User-Agent':'Open-Math-Research'}),timeout=18))
            assert isinstance(d['earliest'],dict)
            if service=='queue':assert d['live'] is True
            return service,d['earliest']
        except (OSError,ValueError):
            if i==2:raise
            time.sleep(i+1)
jobs=[(s,paths[i:i+12]) for i in range(0,len(paths),12) for s in ['pending','queue']]
now={'pending':{},'queue':{}}
with ThreadPoolExecutor(4) as pool:
    for s,items in pool.map(priority,jobs):now[s].update(items)
seen={}
for r in records:
    for entry in (r,r.get('prerequisite')):
        if entry:seen[entry['path']]=entry['priority']
def get(s,path):
    keys={path.lower(),Path(path).stem.lower()}
    return next((v for k,v in now[s].items() if k.lower() in keys),None)
changes=[]
for path,old in seen.items():
    for s in now:
        was=old.get(s);current=get(s,path)
        if bool(was)!=bool(current):changes.append({'path':path,'service':s,'previous':was,'current':current})
out={'at':datetime.now(timezone.utc).isoformat(),'scope':len(paths),'priority_change_count':len(changes),
     'changes':changes,'pending_or_queue':now}
(base/'LATEST-PUBLIC-PRIORITY.json').write_text(json.dumps(out,indent=2)+'\n')
print(str({k:len(v) for k,v in now.items()}),len(changes),flush=True)
for c in changes: print(c['service'],c['path'],bool(c['previous']),bool(c['current']),flush=True)
