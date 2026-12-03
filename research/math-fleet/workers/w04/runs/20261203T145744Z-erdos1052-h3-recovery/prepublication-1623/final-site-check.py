from pathlib import Path
import subprocess, urllib.request, urllib.parse, json, datetime, hashlib, tempfile, os, concurrent.futures
p=Path(__file__).resolve().parent
c=json.loads((p.parent/'candidate.json').read_bytes())
a=json.loads((p.parent/'prepublication-audit/canonical-inspection.json').read_bytes()); t=next(iter(a['ancestor_proof_entries'])); family=set(a['ancestor_proof_entries'])
site=json.loads((p.parent/'site-registration-live-reads.json').read_bytes())
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def get(url):
 req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-read-only','Accept':'application/json'})
 with urllib.request.urlopen(req,timeout=20) as r:
  raw=r.read();return r.status,r.headers.get('Date'),hashlib.sha256(raw).hexdigest(),json.loads(raw)
def read(k,url):
 try:
  st,at,sha,j=get(url);out={'http':st,'server_date':at,'sha256':sha}
  if k=='files':v={'count':len(j),'rows':[{x:r.get(x) for x in ('filename','status','previous_filename') if x in r} for r in j]}
  elif k=='compare':v={x:j.get(x) for x in ('status','ahead_by','behind_by','total_commits')};v['merge_base']=j.get('merge_base_commit',{}).get('sha')
  elif k=='solved':
   rows=j['solved'] if isinstance(j,dict) and 'solved' in j else j
   if isinstance(rows,dict):ids=set(rows)
   else:ids={x if isinstance(x,str) else x['problem_id'] for x in rows}
   v={'count':len(rows),'id_count':len(ids),'matches':sorted(ids.intersection(family)),'sample_schema':list(rows[0]) if isinstance(rows,list) and rows and isinstance(rows[0],dict) else list(j)[:4] if isinstance(j,dict) and rows is not j else 'id-keyed'}
  elif k=='detail':
   if 'problem' in j:j=j['problem']
   v={x:j.get(x) for x in ('id','created_at','solved','blocked','refuted','liveAgents','solution')}
  elif k=='board':b=j.get('board') if isinstance(j.get('board'),dict) else j;v={'enabled':b.get('enabled',b.get('board_enabled',j.get('board') if isinstance(j.get('board'),bool) else None)),'team_count':len(b.get('teams',[]))}
  else:v={x:j[x] for x in ('asOf','earliest','enabled','live') if x in j}
  return k,dict(out,evidence=v)
 except Exception as e: return k,{'error':str(e)}
join=','.join('proofs/'+v+'.lean' for v in a['ancestor_proof_entries'])
api='https://api.github.com/repos/lefttosolve2/open-math-agents'
urls={'files':api+'/pulls/186966/files?per_page=100&page=1','compare':api+'/compare/'+c['parent']+'...'+a['canonical']+'?per_page=1','detail':site['detail']['url'],'board':site['board']['url'],'solved':site['solved']['url'],'priority':'https://lefttosolve.com/api/pending?'+urllib.parse.urlencode({'view':'earliest','paths':join,'by':'tharunekam'}),'queue':'https://lefttosolve.com/api/queue?'+urllib.parse.urlencode({'view':'earliest','paths':join})}
urls={k:v for k,v in urls.items() if k in ('detail','board','solved','priority','queue')}
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:rr=dict(ex.map(lambda item:read(*item),urls.items()))
(p/'final-site.json').write_text(json.dumps({'at':now(),'responses':rr},indent=2)+'\n')
for k,r in rr.items():print(k,r.get('evidence',r))
