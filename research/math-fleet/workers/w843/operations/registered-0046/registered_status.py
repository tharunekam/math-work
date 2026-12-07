from pathlib import Path
from hashlib import sha256
from urllib.request import Request,urlopen
from datetime import datetime,timezone
from concurrent.futures import ThreadPoolExecutor
import json
here=Path(__file__).resolve().parent;dest=here/'registered-0046';dest.mkdir(exist_ok=True)
root='Erdos687.erdos_687.parts.iii';keys=['.R3.H1','.R3.H1.R1.H1','.R3.H1.R1.H1.R1.H1']
def check(s):
 n=root+s;url='https://www.lefttosolve.com/api/problems/'+n
 with urlopen(Request(url,headers={'Accept':'application/json','User-Agent':'W843 verify exact registered step independently from weaker ancestor'}),timeout=50) as r:b=r.read();status=r.status
 v=json.loads(b);assert v['id']==n and v['kind']=='step'
 (dest/(n+'.json')).write_bytes(b)
 return n,{k:v.get(k) for k in ['statement','lean','status','solved','blocked','refuted','solution','proofFile','liveAgents']}|{'url':url,'original_sha256':sha256(b).hexdigest(),'http':status,'observed':datetime.now(timezone.utc).isoformat()}
rows=dict(ThreadPoolExecutor(max_workers=2).map(check,keys));(dest/'review.json').write_text(json.dumps(rows,indent=2,ensure_ascii=False)+'\n')
for n,d in rows.items():print(n,{k:d[k] for k in ['status','solved','blocked','refuted','liveAgents']},str(d['solution'])[:90],str(d['statement'])[:160])
