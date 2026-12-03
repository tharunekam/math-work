from pathlib import Path
import json, hashlib, datetime, urllib.request, urllib.parse, subprocess, os, concurrent.futures, time
p=Path(__file__).resolve().parent;a=json.loads((p/'canonical-inspection.json').read_bytes());t=next(iter(a['ancestor_proof_entries'])); anc=set(a['ancestor_proof_entries']); exactpaths={'proofs/'+v+'.lean' for v in anc}
ad=json.loads((p/'advertised-heads.json').read_bytes());repo=(p/'temporary-bare-path.txt').read_text().strip();env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
def git(args):return subprocess.run(['git','-c','protocol.allow=never','-C',repo,*args],env=env,text=True,capture_output=True)
def hit(path):return path in exactpaths
def read(url):
 req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-read-only','Accept':'application/json'})
 for attempt in range(2):
  try:
   with urllib.request.urlopen(req,timeout=20) as r:return json.load(r)
  except Exception as x:
   if attempt:raise
def date():return datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace('+00:00','Z')
api='https://api.github.com/repos/lefttosolve2/open-math-agents';base=json.loads((p/'pr-inventory.json').read_bytes())['through'];end=date();q='repo:lefttosolve2/open-math-agents is:pr is:open updated:'+base+'..'+end
s=read('https://api.github.com/search/issues?'+urllib.parse.urlencode({'q':q,'per_page':100,'advanced_search':'true'})); assert s['total_count']==len(s['items']) and not s['incomplete_results']
new=[x['number'] for x in s['items']]; rows={int(n):v for n,v in ad['heads'].items()};rows.update({n:None for n in ad['unadvertised']});rows.update({n:None for n in new})
def inspect(entry):
 n,h=entry
 if h:
  r=git(['ls-tree',h+':proofs','--',*[x.removeprefix('proofs/') for x in sorted(exactpaths)]])
  if r.returncode==0:
   tp=git(['rev-parse',h+':proofs']).stdout.strip();return n,{'head':h,'method':'local immutable whole proofs tree','proofs_tree':tp,'hits':r.stdout.splitlines()}
 try:
  meta=read(api+'/pulls/'+str(n));head=meta['head']['sha'];cnt=meta['changed_files'];state=meta['state'];pg=1;files=[]
  while len(files)<cnt or pg==1:
   fls=read(api+'/pulls/'+str(n)+'/files?per_page=100&page='+str(pg));files.extend(fls);pg+=1
   if len(fls)<100:break
  assert len(files)==cnt
  want=[q for v in files for q in (v['filename'],v.get('previous_filename','')) if q];assert len({f['filename'] for f in files})==cnt
  return n,{'head':head,'state':state,'method':'GitHub whole PR changed-file list','count':cnt,'pages':pg-1,'filename_set_sha256':hashlib.sha256(('\n'.join(sorted(want))+'\n').encode()).hexdigest(),'hits':[z for z in want if hit(z)],'previously_advertised':h}
 except Exception as e:return n,{'head':h,'error':str(e)}
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as e: res=dict(e.map(inspect,rows.items()))
out={'since':base,'through':end,'new_search_count':len(new),'new_search_prs':new,'inspected_at':date(),'checked_paths':sorted(exactpaths),'records':res};(p/'PR-proof-tree-inspection.json').write_text(json.dumps(out,indent=2)+'\n')
print('trees,files,misses,hits',sum(v.get('method','').startswith('local') for v in res.values()),sum(v.get('method','').startswith('GitHub') for v in res.values()),[(n,v) for n,v in res.items() if 'error' in v],[(n,v['hits']) for n,v in res.items() if v.get('hits')],len(new),flush=True)
