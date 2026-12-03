from pathlib import Path
import tempfile,os,subprocess,json,datetime
p=Path(__file__).resolve().parent
e=json.loads((p/'public-delta-evidence.json').read_bytes())['recent-prs'];prior=json.loads((p/'pr-delta-inspection.json').read_bytes());files=json.loads((p/'filename-fallbacks.json').read_bytes());scope=prior['scope'];expected=set(scope)
dirs=set()
for folder in [Path('/tmp'),p.parents[1]]:
 for root,sub,fs in os.walk(folder):
  for avoid in ['.lake','build','lean-runtime','bin','share','lib','src','target','node_modules','Downloads','data','tools','proofs','reductions','statements']: 
   if avoid in sub:sub.remove(avoid)
  if 'objects' in sub and 'HEAD' in fs and 'config' in fs:
   dirs.add(str(Path(root,'objects')));sub.clear()
with tempfile.TemporaryDirectory(prefix='w04-read-union-') as td:
 repo=Path(td);subprocess.run(['git','-C',td,'init','--quiet','--bare'],check=True)
 (repo/'objects/info/alternates').write_text('\n'.join(sorted(dirs))+'\n'); rows={}
 for n,item in e['records'].items():
  sha=item['head'];old=prior['records'][n]; fallback=files.get(n,{})
  if old.get('head')==sha and 'error' not in old:rows[n]=old;continue
  q=subprocess.run(['git','-c','protocol.allow=never','-C',td,'ls-tree','-r',sha,'--',*scope],capture_output=True,env=dict(os.environ,GIT_NO_LAZY_FETCH='1'))
  if not q.returncode:rows[n]={'head':sha,'method':'complete immutable tree located in accumulated local read-only Git object stores','hits':q.stdout.decode().splitlines()};continue
  if 'filenames' in fallback:rows[n]={'head':sha,'method':'GitHub fully paginated changed file list at adjacent observation','hits':sorted(set(fallback['filenames'])&expected),'count':len(fallback['filenames'])};continue
  m=json.loads((p/'pr-heads-updated.json').read_bytes()).get(n,{})
  if m.get('head')==sha and m.get('changed_files')==0:rows[n]={'head':sha,'method':'GitHub reports zero changed files','hits':[]};continue
  rows[n]={'head':sha,'repo':item['repo'],'base':item['base'],'head_branch':item['head_branch'],'unresolved':True}
 out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'object_stores':len(dirs),'records':rows}
 (p/'pr-local-union.json').write_text(json.dumps(out,indent=2)+'\n');print('unresolved',{n:v['repo'] for n,v in rows.items() if 'unresolved' in v});print('hits',[(n,v['hits']) for n,v in rows.items() if v.get('hits')])
