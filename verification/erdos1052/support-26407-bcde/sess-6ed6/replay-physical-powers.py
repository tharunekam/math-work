from collections import Counter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
import sys,json,os,subprocess,hashlib,shutil,time,gzip
from tempfile import mkdtemp
sys.path.insert(0,'/workspace/scratch/5a47c030ef80/run54')
import replay_checkout as base
out=Path(__file__).resolve().parent
repo=Path('/tmp/6ed6-pr1052')
release=Path('/workspace/scratch/619c7e5ce9e8/e1052-20261208/kernel-complete/lean-4.33.1-linux')
hot=Path('/tmp/6070-lean/fork-recheck/hot-runtime/lib/lean')
commit='3df999705503e7d77be68de9e654932a839c8b80'
target='Support26407BCDEBeyondPhysicalPowers'
work=Path(mkdtemp(prefix='6ed6-physical-powers-',dir='/dev/shm'))
src=work/'sources';obj=work/'objects';tracepath=out/'checks';temp=work/'tmp'
for path in [src,obj,temp]:path.mkdir()
tracepath.mkdir(exist_ok=True)
assert not any(obj.iterdir())
sparse=work/'kernel-sysroot';lib=sparse/'lib/lean'
base.expose_init(hot,lib)
compiler=release/'bin/lean';checker=release/'bin/leanchecker'
ev={**os.environ,'LD_LIBRARY_PATH':str(hot),'LEAN_PATH':str(obj)+':'+str(lib),'LEAN_NUM_THREADS':'1','MIMALLOC_PURGE_DELAY':'0','TMPDIR':str(temp)}
ev.pop('LEAN_SYSROOT',None)
version=subprocess.check_output([str(compiler),'--version'],env=ev,text=True).strip()
assert base.PIN in version
meta={'target':target,'source_commit':commit,'compiler':version,'verified':[],'status':'running','work_dir':str(work),'module_count':None,'independently_verified_source_git_blobs':True,'empty_initial_project_object_directory':True,'lean_path':ev['LEAN_PATH'],'compile_arguments':['-j1','-DElab.async=false','-DwarningAsError=true'],'kernel_sysroot':str(sparse),'max_concurrent_modules':3}
save=lambda:base.save(tracepath/'summary.json',meta)
save()
cache=base.check_init(hot);meta['stock_init_cache']=cache;save()
print('Stock Init checked',cache,flush=True)
tree={}
for l in base.git(repo,'ls-tree','-rz',commit,'--','lemmas').split(b'\0'):
 if l:
  m,p=l.split(b'\t',1);tree[p.decode()]=m.split()[2].decode()
sources={};deps={}
process=subprocess.Popen(['git','-C',str(repo),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def visit(name,active):
 if name in active:raise RuntimeError('cycle '+name)
 if name in sources:return
 key='lemmas/'+name.replace('.','/')+'.lean';b=tree[key]
 process.stdin.write((b+'\n').encode());process.stdin.flush()
 hh=process.stdout.readline().decode().split()
 if len(hh)!=3 or hh[:2]!=[b,'blob']:raise RuntimeError('missing public git object '+str(hh))
 content=process.stdout.read(int(hh[2]));assert process.stdout.read(1)==b'\n'
 assert hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()==b
 rel=Path(key).relative_to('lemmas');f=src/rel;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(content)
 needs=[]
 for line in content.decode().splitlines():
  match=base.IMPORT.match(line.split('--',1)[0].strip())
  if match:
   for k in match[1].split():
    if base.MODULE.fullmatch(k):
     if 'lemmas/'+k.replace('.','/')+'.lean' in tree:needs.append(k);visit(k,active|{name})
     elif k!='Init' and not k.startswith('Init.'):raise RuntimeError('unbound import '+k)
 deps[name]=set(needs);sources[name]=(rel,b,hashlib.sha256(content).hexdigest())
visit(target,set());process.stdin.close();assert process.wait()==0
binding={k:v[1] for k,v in sources.items()};(out/'source-git-blobs.json').write_text(json.dumps(binding,sort_keys=True,indent=2)+'\n')
meta['module_count']=len(sources);save();print('Bound',len(sources),'Git sources',str(work),flush=True)
def runone(name):
 rel,blob,sha=sources[name];targetfile=(obj/rel).with_suffix('.olean');targetfile.parent.mkdir(exist_ok=True,parents=True)
 tr={'module':name,'source_commit':commit,'compiler':version,'source_git_blob':blob,'source_sha256':sha,'direct_project_dependencies':sorted(deps[name])}
 for stage,cmd,env in [('compile',[str(compiler),'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(targetfile),str(rel)],ev),('kernel',[str(checker),'-v',name],{**ev,'LEAN_SYSROOT':str(sparse)})]:
  t=time.monotonic();proc=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors='replace')
  tr[stage]={'command':cmd,'exit':proc.returncode,'output':proc.stdout,'elapsed_seconds':round(time.monotonic()-t,3)}
  if proc.returncode or 'sorryAx' in proc.stdout:
   return name,tr,False
 tr['olean_sha256']=base.file_hash(targetfile);return name,tr,True
pending=set(sources);done=set();running={};retry=[];old={};started=time.monotonic();last_report=0
with ThreadPoolExecutor(3) as pool:
 while pending or running or retry:
  # An interrupted job is retried alone to distinguish resource contention.
  if retry or any(n in old for n in running.values()):
   if not running and retry:
    n=retry.pop(0);running[pool.submit(runone,n)]=n
  else:
   for n in sources:
    if len(running)>=3:break
    if n in pending and deps[n]<=done:
     pending.remove(n);running[pool.submit(runone,n)]=n
  if not running:raise RuntimeError('DAG stalled')
  ready,_=wait(running,return_when=FIRST_COMPLETED)
  for fu in ready:
   n=running.pop(fu);name,tr,ok=fu.result()
   if not ok:
    rt=(tr.get('kernel') or tr['compile'])['exit']
    old.setdefault(n,[]).append(tr)
    if rt==-9 and len(old[n])<=3:
     retry.append(n);print(n,'SIGKILL retry',len(old[n]),flush=True);continue
    tr['prior_attempts']=old[n][:-1];base.save(tracepath/(n+'.json'),tr);meta.update(status='failed',failed=n);save();raise RuntimeError(n+str(tr))
   if old.get(n):tr['prior_attempts']=old[n]
   base.save(tracepath/(n+'.json'),tr);done.add(n);meta['verified'].append(n);save()
   print(f'[{len(done)}/{len(sources)}] {n}',flush=True)
assert done==set(sources) and not pending and not retry
assert meta['verified'][-1]==target
meta.update(status='passed',elapsed_seconds=round(time.monotonic()-started,3));save()
trace=[json.loads((tracepath/(n+'.json')).read_text()) for n in meta['verified']]
full={'summary':meta,'source_bindings':binding,'checks':trace}
data=gzip.compress(json.dumps(full,indent=2).encode(),mtime=0);(out/'full-replay.json.gz').write_bytes(data)
summary={'session':'sess-20261209-0503-6ed6','source_commit':commit,'target':target,'toolchain':version,'verified_unique_module_count':len(trace),'verified_compile_and_kernel_commands':len(trace)*2,'empty_initial_project_object_directory':True,'all_sources_read_from_git_cat_file':True,'verified_stock_init':cache,'compiled_only_project_search_root':str(obj),'lean_path':ev['LEAN_PATH'],'transient_killed_attempts':{k:len(v) for k,v in old.items()},'whole_graph_final_stdout':trace[-1]['compile']['output'],'whole_graph_fresh_kernel_stdout':trace[-1]['kernel']['output'],'compressed_full_receipts_sha256':hashlib.sha256(data).hexdigest(),'compressed_full_receipts_bytes':len(data),'wall_seconds_after_source_binding':meta['elapsed_seconds']}
base.save(out/'full-replay-summary.json',summary);print(json.dumps(summary,indent=2),flush=True)
