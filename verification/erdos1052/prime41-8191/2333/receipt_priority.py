"""Read-only verification of filing history for one exact registered proof."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json, time, urllib.request
from pathlib import Path
from urllib.parse import urlencode
TARGET='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1'
ROOT='https://lefttosolve.com/api/'
PATH='proofs/'+TARGET+'.lean'

def query(endpoint, params):
    url=ROOT+endpoint+'?'+urlencode(params)
    req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-phase1','Accept':'application/json','Cache-Control':'no-cache'})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req,timeout=25) as response:
                return json.load(response)
        except OSError:
            if attempt==2: raise
            time.sleep(0.5)
def check():
    head=query('receipts',{'limit':1})['head']
    cap=head['seq']
    starts=list(range(0,cap,1000))
    def page(start):return query('receipts',{'after':start,'limit':1000})['receipts']
    prev='0'*64
    count=0
    matches=[]
    with ThreadPoolExecutor(max_workers=6) as workers:
        for start,rows in zip(starts,workers.map(page,starts)):
            assert count==start
            expected=min(1000,cap-start)
            assert len(rows)>=expected
            for row in rows[:expected]:
                count+=1
                line=row['line']
                fields=line.split(' ')
                assert row['seq']==count and fields[0]=='r1' and int(fields[1])==count
                assert fields[-1]==prev and sha256(line.encode()).hexdigest()==row['entryHash']
                prev=row['entryHash']
                path=fields[4]
                if path.startswith('proofs/') or path.startswith('reductions/'):
                    un=path.split('/',1)[1].removesuffix('.lean')
                    if un==TARGET or un.startswith(TARGET+'.'):
                        matches.append(dict(seq=count,path=path,author=fields[3],received=fields[2],hash=prev))
    assert prev==head['hash'] and count==cap
    queue=query('queue',{'paths':PATH,'view':'earliest'})
    pending=query('pending',{'paths':PATH,'view':'earliest','by':'tharunekam'})
    assert queue['live'] and queue['enabled'] and isinstance(queue['earliest'],dict) and isinstance(pending['earliest'],dict)
    result=dict(target=TARGET,elapsed_at=datetime.now(timezone.utc).isoformat(),head=head,rows=count,pages=len(starts),exact_or_descendant=matches,queue=queue,pending=pending)
    dest=Path(__file__).with_name('signed-priority.json')
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':check()
