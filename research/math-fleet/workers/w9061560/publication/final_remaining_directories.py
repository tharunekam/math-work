"""Fetch only the actual unresolved historical source trees and hash-check all their Green names."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,json,re,subprocess,tempfile
W=Path(__file__).resolve().parents[1];D=W/'clearance-0143';reg=W.parent/'dec6-registry'
j=json.load(gzip.open(D/'green-joined-through-0236.json.gz'));left=j['unresolved'];sources={}
def lines(p):return[json.loads(v)for v in p.read_text().splitlines()if v.endswith('}')]if p.exists()else []
for n in ['2318','2330','2348','0009']:
 sources.update(json.loads((reg/f'clearance-{n}-native.json').read_bytes())['source_directories'])
for p in [D/'roots-for-green.jsonl',D/'original-tree-results.jsonl',W.parent/'w870/release-0103/original-tree-results.jsonl',W.parent/'w870/release-0119/original-tree-results.jsonl']:
 for v in lines(p):
  sources[v['head']]=v.get('dirs',v.get('source_directories'))
for n in ['0155','0214','0220','0236']:
 for name in ['original-sources.jsonl','original-tree-results.jsonl']:
  for v in lines(reg/'next-leaf-reads'/('clearance-'+n)/name):
   sources[v['head']]=v.get('folders',v.get('source_directories'))
known={}
for name in ['small-family-dirs.jsonl','green-filename-coverage.jsonl','adjacent-source-directories.jsonl']:
 for v in lines(D/name):known[v['oid']]=v['names']
need=sorted({sources[h][f]for _,h in left if h in sources for f in ('proofs','reductions')if sources[h][f]not in known})
print('unresolved pairs',len(left),'unmapped',[(n,h)for n,h in left if h not in sources],'missing original trees',len(need),flush=True)
pat=re.compile(rb'(?:100644|100755|120000|40000) (Green14\.W_3_15\.[^\0]*)\0')
with tempfile.TemporaryDirectory(dir=D)as t:
 subprocess.run(['git','init','-q','--bare',t],check=True)
 alts=[D/'root-and-tree-cache.git',D/'families.git',reg/'oma.git',reg/'67599-forest.git']
 (Path(t)/'objects/info/alternates').write_text(''.join(str(p/'objects')+'\n'for p in alts if p.is_dir()))
 git=['git','--no-lazy-fetch','-C',t]
 def scan(h):
  x=subprocess.run(git+['cat-file','tree',h],capture_output=True)
  if x.returncode:return False
  raw=x.stdout;assert hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h
  known[h]=[m[1].decode()for m in pat.finditer(raw)]
  with (D/'adjacent-source-directories.jsonl').open('a')as f:print(json.dumps(dict(oid=h,names=known[h],method='original_historical_git_tree')),file=f)
  return True
 need=[h for h in need if not scan(h)]
 for k in range(0,len(need),4):
  group=need[k:k+4]
  for attempt in range(2):
   try:
    subprocess.run(git+['-c','pack.threads=1','fetch','--quiet','--no-tags','--no-auto-gc','--no-write-fetch-head','--depth=1','--filter=blob:none','--stdin','https://github.com/lefttosolve2/open-math-agents.git'],input=('\n'.join(group)+'\n').encode(),capture_output=True,timeout=120)
   except subprocess.TimeoutExpired:pass
   group=[h for h in group if not scan(h)]
   if not group:break
  print(k+4,'/',len(need),'unreadable',group,flush=True)
print('original source directory pass complete',flush=True)
