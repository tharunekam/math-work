from pathlib import Path
import json,datetime,tempfile,concurrent.futures,subprocess,urllib.request,os
from native_read import git,tree_fetch
p=Path(__file__).resolve().parent;old=p.parent/'prepublication-audit';prev=json.loads((old/'PR-proof-tree-inspection.json').read_bytes());heads=json.loads((p/'pr-heads-updated.json').read_bytes());inv=json.loads((p/'pr-inventory.json').read_bytes());scope=prev['checked_paths'];expected={str(v['pr']) for v in inv['searches']['all_updated']['rows']};assert set(heads)==expected
cached=Path((old/'temporary-bare-path.txt').read_text().strip())
def inspect(kw):
 n,meta=kw
 if 'head' not in meta:return n,dict(error='missing PR metadata',detail=meta)
 h=meta['head'];base=prev['records'].get(n,{})
 if h==base.get('head') and 'hits' in base and 'error' not in base:return n,dict(head=h,method='unchanged exact head from prior complete 7-path inspection',hits=base['hits'])
 if cached.is_dir():
  z=git(cached,'ls-tree','-r',h,'--',*scope,check=False)
  if z.returncode==0:return n,dict(head=h,method='complete immutable Git tree from shared alternate',hits=z.stdout.decode().splitlines())
 try:
  with tempfile.TemporaryDirectory(prefix='w04h3-pr-delta-') as tmp:
   repo=Path(tmp);git(repo,'init','--quiet','--bare');pk=tree_fetch(repo,meta['repo'],h)
   z=git(repo,'ls-tree','-r',h,'--',*scope);return n,dict(head=h,method='complete foreign-head Git tree',pack_sha256=pk,hits=z.stdout.decode().splitlines())
 except Exception as e: err=str(e)
 try:
  rows=[]
  while True:
   pg=len(rows)//100+1;u='https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/'+n+'/files?per_page=100&page='+str(pg);req=urllib.request.Request(u,headers={'User-Agent':'math-fleet-read-only'})
   with urllib.request.urlopen(req,timeout=12) as r:page=json.load(r)
   rows+=page
   if len(page)<100:break
  assert len(rows)==meta['changed_files'];valid=[s for x in rows for s in (x['filename'],x.get('previous_filename','')) if s];return n,dict(head=h,method='complete public PR changed-files list',count=len(rows),hits=[x for x in valid if x in scope])
 except Exception as e:return n,dict(head=h,error=str(e),tree_error=err)
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as e: rows=dict(e.map(inspect,heads.items()))
out={'from':inv['since'],'through':inv['through'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':scope,'records':rows};(p/'pr-delta-inspection.json').write_text(json.dumps(out,indent=2)+'\n');print('unresolved',[(n,z) for n,z in rows.items() if 'error' in z],'hits',[(n,z['hits']) for n,z in rows.items() if z.get('hits')],flush=True)
