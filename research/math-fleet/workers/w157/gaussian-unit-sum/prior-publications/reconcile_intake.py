import json,subprocess,concurrent.futures,urllib.parse
from pathlib import Path
f=Path(__file__).resolve().parent
rows=json.loads((f/'intake-68.json').read_bytes());keys=[r['p'] for r in rows]
work='inspect/score2/fork.git'
def git(*args):return subprocess.check_output(['git','-C',work,*args]).decode().strip()
url='https://github.com/lefttosolve2/open-math-agents.git'
git('fetch','--quiet','--no-tags','--no-auto-maintenance','--depth=1','--filter=blob:none',url,'+refs/heads/main:refs/intake-audit/canonical')
head=git('rev-parse','refs/intake-audit/canonical');present={}
for line in git('ls-tree','-r',head,'--',*keys).splitlines():
 if line:
  h,p=line.split('\t');present[p]=h.split()[2]

def get(entry):
 name,chunk=entry;qs={'view':'earliest','paths':','.join(chunk)}
 if name=='pending':qs['by']='tharunekam'
 u='https://www.lefttosolve.com/api/'+name+'?'+urllib.parse.urlencode(qs)
 j=json.loads(subprocess.check_output(['curl','-fsSL','--max-time','30','-A','Mozilla/5.0',u]));return name,j['earliest']
lookup={'queue':{},'pending':{}}
items=[(n,keys[i:i+8]) for i in range(0,len(keys),8) for n in lookup]
with concurrent.futures.ThreadPoolExecutor(4) as workers:
 for n,res in workers.map(get,items):lookup[n].update(res)
res={p:{'blob':present.get(p),'signed':lookup['queue'].get(p),'pending':lookup['pending'].get(p)} for p in keys}
(f/'intake-outcomes.json').write_text(json.dumps({'canonical':head,'files':res},indent=2))
from collections import Counter
print('head',head,'counts',Counter('canonical' if v['blob'] else 'signed' if v['signed'] else 'pending_pr' if v['pending'] else 'none' for v in res.values()))
print('missing', [p for p,v in res.items() if not any(v.values())]);print('different_canonical_blob',[(r['p'],r['b'],present[r['p']]) for r in rows if r['p'] in present and r['b'] and r['b']!=present[r['p']]])
