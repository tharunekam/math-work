from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
import json,urllib.request,hashlib,re
p=Path(__file__).resolve().parent
url='https://api.github.com/repos/tharunekam/math-work/issues'
t='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3'
matches={'exact_target':t.lower(),'exact_head':'c70e934a2b4605746b8c467079ff16b3a13d48e2','short_head':'c70e934','proof_recovery':'108944','cli_archive':'f61414bb61fcbc8640abba916f51e53e22942243','verdict_archive':'50e8d31cb57c8ad514c6210d381e5a6ddae3e028','hosted_run':'47148912164','Erdos1052':'erdos1052','Erdős 1052':'erdős 1052'}
def retrieve(k):
 endpoint='/comments?per_page=100' if k=='comments' else '?state=all&per_page=100';next_url=url+endpoint;records=[];pages=[]
 try:
  while next_url:
   request=urllib.request.Request(next_url,headers={'User-Agent':'math-fleet-read-only','Accept':'application/json'})
   with urllib.request.urlopen(request,timeout=15) as r:
    raw=r.read();li=r.headers.get('Link','');j=json.loads(raw);pages.append({'server_utc':r.headers.get('Date'),'count':len(j),'sha256':hashlib.sha256(raw).hexdigest()})
   records.extend(j);ns=re.findall(r'<([^>]+)>; rel="next"',li);next_url=ns[0] if ns else ((url+endpoint+'&page='+str(len(pages)+1)) if len(j)==100 else None)
  result=[]
  for o in records:
   if k=='issues' and o.get('pull_request'):continue
   number=o['number'] if k=='issues' else int(o['issue_url'].rsplit('/',1)[-1]);s=(o.get('title','')+' '+(o.get('body') or '')).lower();terms=[a for a,v in matches.items() if v in s]
   if k=='issues' or terms:result.append({'number':number,'title':o.get('title'),'state':o.get('state'),'matches':terms,'url':o['html_url']})
  return k,{'pages':pages,'returned':len(records),'rows':result}
 except Exception as e:return k,{'error':repr(e),'completed_pages':pages}
with ThreadPoolExecutor(max_workers=2) as ex: data=dict(ex.map(retrieve,['issues','comments']))
issues={r['number'] for r in data['issues'].get('rows',[])};cdata=data['comments'];cdata['matching_issue_comments']=[z for z in cdata.pop('rows',[]) if z['number'] in issues]
result={'at':datetime.now(timezone.utc).isoformat(),'repository':'tharunekam/math-work','issue_states':'all','query':'all issue titles, bodies and repository issue comments; PR items excluded','search_terms':matches,**data}
(p/'all-state-dedup.json').write_text(json.dumps(result,indent=2)+'\n')
print('pages',[(k,[(x['count']) for x in v.get('pages',[])],v.get('error')) for k,v in data.items()]);print('all issues',len(issues),'possible',[(i['number'],i['title'],i['matches']) for i in data['issues'].get('rows',[]) if i['matches']],'comment_hits',cdata['matching_issue_comments'])
