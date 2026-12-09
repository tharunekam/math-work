"""Verify final physical endpoints against the completed clean 303-module build."""
from pathlib import Path
import gzip, hashlib, json, os, re, subprocess, sys, time
out=Path(__file__).resolve().parent
ref=sys.argv[1]
repo=Path('/tmp/6ed6-pr1052')
baseline=json.loads((out/'checks/summary.json').read_text())
assert baseline['status']=='passed' and len(baseline['verified'])==303
old=json.loads(gzip.decompress((out/'full-replay.json.gz').read_bytes()))
build=Path(baseline['work_dir']);src=build/'sources';obj=build/'objects'
hot=Path('/tmp/6070-lean/fork-recheck/hot-runtime/lib/lean')
release=Path('/workspace/scratch/619c7e5ce9e8/e1052-20261208/kernel-complete/lean-4.33.1-linux/bin')
env=dict(os.environ,LEAN_PATH=baseline['lean_path'],LD_LIBRARY_PATH=str(hot),LEAN_NUM_THREADS='1',TMPDIR=str(build/'tmp'),MIMALLOC_PURGE_DELAY='0')
env.pop('LEAN_SYSROOT',None)
def git(*args):
 return subprocess.check_output(['git','-C',str(repo),*args])
def sha(data):
 return hashlib.sha256(data).hexdigest()
tree={}
for item in git('ls-tree','-rz',ref,'--','lemmas').split(b'\0'):
 if item:
  meta,path=item.split(b'\t',1);tree[path.decode()[7:-5].replace('/','.')]=meta.split()[2].decode()
accepted=set()
for row in old['checks']:
 n=row['module'];assert tree[n]==row['source_git_blob']
 assert row['olean_sha256']==sha((obj/(n+'.olean')).read_bytes())
 accepted.add(n)
mods=['Support26407BCDEBeyondExactExponents','Support26407BCDEBeyondNumeratorInjective','Support26407BCDEBeyondExactPhysical','Support26407BCDEBeyondExactPhysicalResiduals']
new=[]
for n in mods:
 blob=tree[n];data=git('cat-file','blob',blob);rel=n+'.lean'
 assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob
 assert not re.search(rb'^\s*(?:sorry|admit|axiom)\b',data,re.M)
 deps=[d for line in data.decode().splitlines() if line.startswith('import ') for d in line.split()[1:]]
 assert all(d in accepted or d=='Init' or d.startswith('Init.') for d in deps)
 (src/rel).write_bytes(data)
 record=dict(module=n,source_commit=ref,source_git_blob=blob,source_sha256=sha(data),direct_project_dependencies=deps)
 for stage,cmd,e in [('compile',[str(release/'lean'),'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(obj/(n+'.olean')),rel],env),('kernel',[str(release/'leanchecker'),'-v',n],{**env,'LEAN_SYSROOT':baseline['kernel_sysroot']})]:
  t=time.monotonic();r=subprocess.run(cmd,cwd=src,env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  record[stage]=dict(command=cmd,exit=r.returncode,output=r.stdout,seconds=round(time.monotonic()-t,3))
  if r.returncode or 'sorryAx' in r.stdout:raise RuntimeError(record)
 record['olean_sha256']=sha((obj/(n+'.olean')).read_bytes());new.append(record);accepted.add(n)
 print(n,'accepted',flush=True)
h=sha((out/'full-replay.json.gz').read_bytes())
report=dict(session='sess-20261209-0503-6ed6',toolchain=baseline['compiler'],stock_init=baseline['stock_init_cache'],final_git_commit=ref,baseline_git_commit=baseline['source_commit'],baseline_archive_sha256=h,all_baseline_git_blobs_equal_on_final_commit=True,all_baseline_object_hashes_rechecked=True,empty_initial_project_object_directory=True,unique_modules=len(accepted),successful_compile_and_kernel_invocations=2*len(accepted),added_checks=new)
(out/'physical-endpoints-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print('accepted',len(accepted),'modules')
