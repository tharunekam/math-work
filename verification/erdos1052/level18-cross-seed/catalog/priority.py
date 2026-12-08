"""Look for existing signed filings for each of the two proposed paths."""
import json
from pathlib import Path
import urllib.error
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from check import FILES

rows = []
for path in FILES:
    url = 'https://lefttosolve.com/api/queue?' + urlencode({'view':'earliest', 'paths':path})
    req = Request(url, headers={'User-Agent':'tharunekam-math-work/1.0', 'Accept':'application/json'})
    try:
        with urlopen(req,timeout=20) as response:
            body = json.load(response)
        # Keep the shape and exact-path rows. Never infer clear priority from an unknown schema.
        def matches(node):
            if isinstance(node,dict):
                if path in [v for v in node.values() if isinstance(v,str)]:
                    yield {k:v for k,v in node.items() if k in {'path','file','status','state','id','github','handle','receivedAt','received_at','sha256','pr','prNumber'}}
                else:
                    for value in node.values():yield from matches(value)
            elif isinstance(node,list):
                for value in node:yield from matches(value)
        item = {'path':path,'http_status':200,'keys':list(body) if isinstance(body,dict) else ['array'],
                'matches':list(matches(body))}
        for k in ('mode','view','next','degraded','total','count'):
            if isinstance(body,dict) and k in body:item[k]=body[k]
    except (TimeoutError, OSError, ValueError) as exc:
        item = {'path':path,'error':str(exc),'http_status':getattr(exc,'code',None)}
    rows.append(item)
dest=Path('results')
dest.mkdir(exist_ok=True)
(dest/'priority.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(rows))
