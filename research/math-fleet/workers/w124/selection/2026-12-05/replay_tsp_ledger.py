"""Replay every public hash-linked receipt, retaining only the chosen root and page boundaries."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen,Request
import hashlib,json,time,sys
p=Path(__file__).parent
def get(a,n):
    url=f'https://www.lefttosolve.com/api/receipts?after={a}&limit={n}'
    for i in range(3):
        try:
            with urlopen(Request(url,headers={'User-Agent':'fleet-receipt-verifier/1.0'}),timeout=25) as resp:return json.load(resp)
        except Exception as exc:err=exc;time.sleep(1+i)
    raise err
head=get(0,1)['head'];top=head['seq'];paths={'proofs/mo-515627.lean','statements/mo-515627.lean','reductions/mo-515627.R1.lean'}
def page(start):
    stop=min(1000,top-start);data=get(start,stop)['receipts'];assert len(data)==stop
    rows=[];digest=hashlib.sha256();prev=None
    for k,r in enumerate(data,start+1):
        parts=r['line'].split();assert int(parts[1])==r['seq']==k
        assert hashlib.sha256(r['line'].encode()).hexdigest()==r['entryHash']
        if prev is not None:assert parts[-1]==prev
        prev=r['entryHash'];digest.update(r['line'].encode()+b'\n')
        if 'mo-515627' in parts[4]:rows.append(r)
    return dict(start=start+1,end=start+len(data),before=data[0]['line'].split()[-1],after=prev,page_sha256=digest.hexdigest()),rows
with ThreadPoolExecutor(max_workers=4) as pool:result=list(pool.map(page,range(0,top,1000)))
pages=[r for r,v in result];hits=[x for _,xs in result for x in xs]
for a,b in zip(pages,pages[1:]):assert a['after']==b['before']
assert pages[-1]['after']==head['hash']
(p/'tsp-historic-ledger.json').write_text(json.dumps(dict(verified_head=head,segments=pages,matching=hits),indent=1)+'\n')
print(top,[(r['seq'],r['line'].split()[3:5]) for r in hits])
