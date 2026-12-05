"""Check immutable PR revisions in native Git, reusing the signed historical caches."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import collections, gzip, hashlib, json, os, re, shutil, sqlite3, subprocess, sys, tempfile, time, zipfile
here=Path(__file__).resolve().parent; workspace=here.parent
sys.path.insert(0,str(workspace/'w68-eligibility-resume/research/math-fleet/workers/w67/preflight'))
import pr_paths
SOURCES=(workspace/'native-small-sample/15917524506.zip',workspace/'shared-w68-receipts/w68-eligibility-47498682840-1.zip')
assert [hashlib.file_digest(p.open('rb'),'sha256').hexdigest() for p in SOURCES]==['247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91','88823c40ca1b5857898f904606284aa0ac4fa56ca437c9fd8c0f2ed491391193']
def open_old(p):
 db=sqlite3.connect(':memory:')
 with zipfile.ZipFile(p) as z:db.deserialize(z.read('cache.sqlite'))
 return db
old_commits=open_old(SOURCES[0]); old_roots=dict(old_commits.execute('SELECT oid,root FROM commits')); old_commits.close(); old_trees=open_old(SOURCES[1])
os.environ.update(GIT_CONFIG_COUNT='3',GIT_CONFIG_KEY_0='pack.threads',GIT_CONFIG_VALUE_0='1',GIT_CONFIG_KEY_1='core.deltaBaseCacheLimit',GIT_CONFIG_VALUE_1='8m',GIT_CONFIG_KEY_2='core.packedGitLimit',GIT_CONFIG_VALUE_2='8m')
TARGETS=tuple(json.loads((here/'eight-scope.json').read_text())['targets'])
assert len(TARGETS)==len(set(TARGETS))==8
SCOPE=hashlib.sha256(json.dumps(TARGETS).encode()).hexdigest()[:16]
DIRS=('proofs','reductions','statements'); pattern=b'(?:'+b'|'.join(re.escape(t.encode()) for t in TARGETS)+b')'; probes={d:re.compile(b' '+pattern+(rb'\.R[0-9]+' if d=='reductions' else b'')+rb'\.lean\x00') for d in DIRS};names={d:re.compile(p.pattern[1:-4]+b'\\Z') for d,p in probes.items()};
db=sqlite3.connect(here/'current-tree-index.sqlite');db.execute('create table if not exists objects(kind text, oid text, data text, primary key(kind,oid))');db.commit(); stored={(a,b):json.loads(c) for a,b,c in db.execute('select kind,oid,data from objects')};
def key(kind):
 return ('eight-'+SCOPE+'/'+kind) if kind in DIRS else kind

def get(kind,sha):
 if (key(kind),sha) in stored:return stored[key(kind),sha]
 if kind=='commit':return old_roots.get(sha)
 if kind=='root':
  row=old_trees.execute('SELECT data FROM trees WHERE kind=? AND oid=?',(kind,sha)).fetchone()
  if row is not None:return json.loads(row[0])
 return None

def parse(kind,raw):
 if kind=='commit':
  h=raw.split(b'\n',1)[0];assert re.fullmatch(rb'tree [a-f0-9]{40}',h); return h[5:].decode()
 if kind!='root' and not probes[kind].search(raw):return {}
 result={};pos=0
 while pos<len(raw):
  split=raw.index(b' ',pos);end=raw.index(b'\0',split);assert end+21<=len(raw);mode=raw[pos:split];path=raw[split+1:end];oid=raw[end+1:end+21].hex();pos=end+21
  if kind=='root' and path in {d.encode() for d in DIRS}:
   assert int(mode,8)==0o40000;result[path.decode()]=oid
  elif kind!='root' and names[kind].fullmatch(path):result[kind+'/'+path.decode()]={'mode':mode.decode(),'object':oid}
 return result

def buffered_trees(kind, group):
 from git_memory import fetch_trees
 result={}
 for start in range(0,len(group),10):
  for oid,raw in fetch_trees(group[start:start+10]).items():
   result[oid]=parse(kind,raw)
 return result

def one(kind,group):
 for attempt in range(3):
  try:
   if kind!='commit' and (os.environ.get('W68_GIT_MEMORY_FOR_TREES')=='1' or shutil.disk_usage(here).free<8*1024*1024):
    return buffered_trees(kind,group)
   for _ in range(18):
    if shutil.disk_usage(here).free>12*1024*1024:break
    time.sleep(4)
   if shutil.disk_usage(here).free<5*1024*1024:raise OSError('Workspace has less than 5 MiB available')
   with tempfile.TemporaryDirectory(dir=here) as tmp:
    pr_paths.git(['init','--bare','-q'],cwd=tmp);pr_paths.git(['remote','add','origin',pr_paths.REMOTE],cwd=tmp);pr_paths.git(['config','remote.origin.promisor','true'],cwd=tmp);pr_paths.git(['config','remote.origin.partialclonefilter','tree:0'],cwd=tmp);pr_paths.fetch(tmp,group,'tree:0');result={};expected=b'commit' if kind=='commit' else b'tree'
    with pr_paths.Reader(tmp) as reader:
     for oid in group:
      raw=reader.get(oid,expected); assert hashlib.sha1(expected+b' '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid;result[oid]=parse(kind,raw)
    return result
  except (OSError,subprocess.SubprocessError,RuntimeError,ValueError) as exc:
   if attempt==2:raise
   print('Retry',kind,len(group),str(exc)[:150],flush=True);time.sleep(2*(attempt+1))

def scan(kind,wanted,size):
 missing=list(dict.fromkeys(k for k in wanted if k and get(kind,k) is None));print('kind',kind,'missing',len(missing),'unique',len(set(wanted)),flush=True)
 groups=[missing[i:i+size] for i in range(0,len(missing),size)]
 with ThreadPoolExecutor(1) as workers:
  for result in workers.map(lambda group:one(kind,group),groups):
   with db:db.executemany('insert or replace into objects values (?,?,?)',((key(kind),k,json.dumps(v,separators=(',',':'))) for k,v in result.items()))
   for k,v in result.items():stored[key(kind),k]=v

for d in DIRS:
 label=b'Erdos687.erdos_687.parts.i';test=label+(b'.R01' if d=='reductions' else b'')+b'.lean';assert names[d].fullmatch(test),(d,names[d],test)
refs=json.loads((here/'upstream-ref-deltas.json').read_text());sha_order=list(dict.fromkeys([s[2] for s in refs['previously_open_changed_head']]+[s[1] for s in refs['observed_after_latest_known_pr'] if s[1]]));
if len(sys.argv)>1:
 sha_order=[s.strip() for s in Path(sys.argv[1]).read_text().splitlines() if s.strip()]
assert all(re.fullmatch('[0-9a-f]{40}',x) for x in sha_order);scan('commit',sha_order,180);roots={sha:get('commit',sha) for sha in sha_order};scan('root',roots.values(),100);dirs={r:get('root',r) for r in dict.fromkeys(roots.values())};
for d in DIRS:scan(d,[dr.get(d) for dr in dirs.values()],24)
file=here/('git-native-eight-'+('refchange' if len(sys.argv)==1 else Path(sys.argv[1]).stem)+'.jsonl.gz'); hits=[]
with gzip.open(file,'wt') as z:
 for sha,r in roots.items():
  ds=dirs[r];paths={k:v for d in DIRS if ds.get(d) for k,v in get(d,ds[d]).items()};rec={'revision':sha,'root':r,'directories':ds,'paths':paths,'scope':SCOPE};print(json.dumps(rec,separators=(',',':')),file=z)
  matches=[k for k in paths if TARGETS[0]+'.' in k and not TARGETS[0]+'i' in k];
  if matches:hits.append((sha,matches))
print('complete',len(roots),str(file),hashlib.file_digest(file.open('rb'),'sha256').hexdigest(),'687(i) matches',hits,flush=True)
