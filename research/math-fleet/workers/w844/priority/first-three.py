"""Confirm exact branch, public desk, and signed priority for the early W844 bundle."""
import concurrent.futures
import datetime
import json
import os
from pathlib import Path
import re
import tempfile

folder=Path(__file__).resolve().parent
functions={}
source=(folder/"audit.py").read_text().split("\ntasks={",1)[0]
exec(compile(source, "audit.py", "exec"),functions)
base="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4"
ids=[base]+[base+".R1.H"+str(n) for n in (1,2)]
paths=["reductions/"+base+".R1.lean"]+["proofs/"+v+".lean" for v in ids[1:]]
functions["IDS"]=ids
functions["names"]={v.lower():v for v in ids}
functions["pattern"]=re.compile(r"(?<![A-Za-z0-9_])(?:"+"|".join(map(re.escape,reversed(ids)))+r")(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))",re.I)
data=functions["result"]
def board():
    from urllib.error import HTTPError
    site=functions["site"]
    signed=site('/api/queue',view='earliest',paths=','.join(paths))
    pending=site('/api/pending',view='earliest',paths=','.join(paths),by='tharunekam')
    cards={}
    data['live']={'signed':signed,'pending':pending,'cards':cards}
    for name in ids:
        try:
            card=site('/api/problems/'+name)
        except HTTPError as e:
            if e.code!=404: raise
            card={'unregistered':True}
        try:
            desk=site('/api/desk/board',problem=name)
        except HTTPError as e:
            if e.code not in (400,404): raise
            desk={'unregistered':True,'team':[],'notes':[]}
        cards[name]={'card':{k:card.get(k) for k in ('id','unregistered','liveAgents','solved','blocked','refuted')},
                     'team':desk.get('team'),'notes':desk.get('notes')}
    data['live']={'signed':signed,'pending':pending,'cards':cards}
def actions():
    tasks={'live':board,'workers':functions['workers'],'canonical':functions['canonical'],'search':functions['search'],
           'fork':lambda:functions['scan_fork']('tharunekam'),'donor':lambda:functions['scan_fork']('VestigeClub'),
           'sieve':lambda:functions['scan_fork']('tushargupta-hy')}
    errors={}
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        work={pool.submit(job):name for name,job in tasks.items()}
        for f in concurrent.futures.as_completed(work):
            name=work[f]
            try: f.result()
            except Exception as exc: errors[name]=str(exc)
    return errors
with tempfile.TemporaryDirectory() as temp:
    os.chdir(temp)
    errors=actions()
    report={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'paths':paths,'errors':errors,**data}
    functions['write_receipt']('first-three',report)
    print('published original source observations; errors',errors)
