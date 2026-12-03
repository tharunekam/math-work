from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import urllib.request,json,datetime,hashlib
p=Path(__file__).resolve().parent
def read(entry):
 key,url=entry
 req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-read-only','Accept':'application/json'})
 try:
  with urllib.request.urlopen(req,timeout=25) as r:raw=r.read();t=r.headers.get('Date')
  j=json.loads(raw);out={'server_date':t,'sha256':hashlib.sha256(raw).hexdigest()}
  if key=='recent-prs':
   ids={x['pr'] for x in json.loads((p/'pr-inventory.json').read_bytes())['searches']['all_updated']['rows']}
   out.update({'count':len(j),'records':{v['number']:{'head':v['head']['sha'],'repo':v['head']['repo']['full_name'],'updated_at':v['updated_at'],'state':v['state'],'base':v['base']['sha'],'head_branch':v['head']['ref']} for v in j if v['number'] in ids},'extra_since_cutoff':[{k:v[k] for k in ('number','title','updated_at')} for v in j if v['updated_at']>'2026-12-03T16:21:45Z']})
  elif key=='site-family':
   rows=j['solved'];out.update({'count':len(rows),'family':{v['problem_id']:{k:v.get(k) for k in ('polarity','outcome','pr_url','variantOf')} for v in rows if v['problem_id'].startswith('Erdos1052.erdos_1052')}})
  return key,out
 except Exception as e:return key,{'error':str(e)}
urls={'recent-prs':'https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?state=open&sort=updated&direction=desc&per_page=60','site-family':'https://lefttosolve.com/api/solved'}
with ThreadPoolExecutor(max_workers=2) as x:r=dict(x.map(read,urls.items()))
(p/'public-delta-evidence.json').write_text(json.dumps(r,separators=(',',':'))+'\n');print([(k,list(v),len(v.get('records',v.get('family',{}))),v.get('error')) for k,v in r.items()])
