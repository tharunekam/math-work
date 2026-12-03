from pathlib import Path
import json,subprocess,urllib.request,urllib.parse,datetime,concurrent.futures,tempfile,os
p=Path(__file__).resolve().parent;since='2026-12-03T16:21:45Z';end='2026-12-03T16:32:00Z'
api='https://api.github.com/repos/lefttosolve2/open-math-agents';scope=json.loads((p/'pr-delta-inspection.json').read_bytes())['scope']
def read(x):
 with urllib.request.urlopen(urllib.request.Request(x,headers={'User-Agent':'math-fleet-read-only'}),timeout=20) as r:return json.load(r),r.headers.get('Date')
q='repo:lefttosolve2/open-math-agents is:pr is:open updated:'+since+'..'+end
urls={'search':'https://api.github.com/search/issues?'+urllib.parse.urlencode({'q':q,'per_page':100,'advanced_search':'true'}),'list':api+'/pulls?state=open&sort=updated&direction=desc&per_page=100'}
def lookup(z):
 k,u=z
 try:return k,read(u)
 except Exception as e:return k,({'error':str(e)},None)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as e:source=dict(e.map(lookup,urls.items()))
j,date=source['search'];ps,ldate=source['list'];out={'since':since,'through':end,'search_date':date,'list_date':ldate,'records':{},'errors':{}}
try:
 assert not j['incomplete_results'] and len(j['items'])==j['total_count']
 ids={v['number'] for v in j['items']};out['from_search']=sorted(ids);recent={v['number'] for v in ps if '2026-12-03T15:26:35Z'<=v['updated_at']<=end};since_rows={v['number'] for v in ps if since<=v['updated_at']<=end};ids|=recent;out['from_pulls_updated_window']=sorted(since_rows);out['extra_unindexed_since_prior_cutoff']=sorted(recent-{v['pr'] for v in json.loads((p/'pr-inventory.json').read_bytes())['searches']['all_updated']['rows']}-set(out['from_search']));out['oldest_observed_updated_in_list']=min(v['updated_at'] for v in ps);updated={v['number']:v['updated_at'] for v in j['items']};heads={v['number']:v['head']['sha'] for v in ps if v['number'] in ids};out['cohort']=sorted(ids)
 assert ids==set(heads)
 prior=json.loads((p/'pr-local-union.json').read_bytes())['records'];prior.update(json.loads((p/'batch-prpack.json').read_bytes())['records'])
 for n,h in heads.items():
  if prior.get(str(n),{}).get('head')==h and prior.get(str(n),{}).get('hits')==[]:out['records'][n]={'head':h,'method':'same hash as completed previous delta','hits':[]}
 new={n:h for n,h in heads.items() if n not in out['records']}
 if new:
  src=(p/'flat-objects.py').read_text().split('def pkt(s):')[1].split('out={}')[0];exec('def pkt(s):'+src)
  with tempfile.TemporaryDirectory(prefix='w04-final-pr-delta-') as t:
   subprocess.run(['git','-C',t,'init','--bare','--quiet'],check=True)
   out['native_pack_bytes']=fetch(t,list(new.values()))
   for n,h in new.items():
    r=subprocess.run(['git','-c','protocol.allow=never','-C',t,'ls-tree','-r',h,'--',*scope],capture_output=True,check=True,env=dict(os.environ,GIT_NO_LAZY_FETCH='1'))
    out['records'][n]={'head':h,'method':'complete immutable PR head tree','hits':r.stdout.decode().splitlines()}
except Exception as e:out['errors']['overall']=repr(e);out['source_errors']={k:v[0].get('error') for k,v in source.items() if isinstance(v[0],dict) and 'error' in v[0]}
out['at']=datetime.datetime.now(datetime.timezone.utc).isoformat();(p/'final-delta-union.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
