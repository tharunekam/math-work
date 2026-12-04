"""Check byte-identical source blocks in fresh private Lean processes."""
from datetime import datetime, timezone
from pathlib import Path
import fcntl, hashlib, json, os, re, resource, signal, sys, subprocess, time
home=Path(__file__).resolve().parent
lane=home.parent
lite=os.getenv('HITTING_LITE')=='1'
direct=os.getenv('HITTING_DIRECT')=='1'
split=os.getenv('HITTING_SPLIT')=='1'
if split:assert direct and lite
p=home/'split' if split else home/'lite-direct' if direct and lite else home/'lite' if lite else home
p.mkdir(exist_ok=True);(p/'tmp').mkdir(exist_ok=True)
rt=Path('/workspace/scratch/993f2fea07fd/lean-env')
lock='/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh'
stand=(lane/'ChunkedEightAudit.lean').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(stand)=='e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474'
core=(lane/'build/HitCore.lean').read_bytes(); op=b'\nnamespace GreenHitting\n';cl=b'\nend GreenHitting\n'
items=[(lane/'chunks'/f'chunk-{i:04}.txt').read_bytes() for i in range(221)]
trail=stand[len(core+op+b''.join(items)):]
assert trail.startswith(b'\ndef eightSeeds :') and stand==core+op+b''.join(items)+trail
oldheader=b'import Mathlib.Tactic\n'; newheader=b'import Lean\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.ByContra\nimport Mathlib.Data.Fintype.Fin\n'
assert core.startswith(oldheader)
buildcore=newheader+core[len(oldheader):] if lite else core
cutfile=(lane/'CutBase.lean').read_bytes();prefix=b'import Mathlib.Tactic';cutbody=cutfile[len(prefix):];frozen=(lane.parent/'formal/KernelBridge.lean').read_bytes();bridge=(lane/'BridgeTail.lean.txt').read_bytes();assert cutfile.startswith(prefix) and frozen.startswith(prefix) and core==frozen+cutbody+bridge
pure_source=b'import Lean'+cutbody; bridge_source=newheader+b'import PureCut'+frozen[len(prefix):]+bridge

def utc():return datetime.now(timezone.utc).isoformat()
def save(path,d):
 t=path.with_suffix(path.suffix+'.tmp');t.write_text(json.dumps(d,indent=2)+'\n');t.replace(path)
def write_once(path,data):
 if path.exists():assert path.read_bytes()==data, f'{path}: immutable mismatch'
 else:path.write_bytes(data)
def rss(pid):
 parent={}; mem={}
 for f in Path('/proc').glob('[0-9]*/stat'):
  try:
   a=f.read_text().rsplit(') ',1)[1].split();q=int(f.parent.name);parent[q]=int(a[1]);mem[q]=int(a[21])*os.sysconf('SC_PAGE_SIZE')//1024
  except (OSError,IndexError,ValueError):continue
 ids={pid}
 while True:
  more={q for q,k in parent.items() if k in ids}-ids
  if not more:break
  ids.update(more)
 return sum(mem.get(q,0) for q in ids),ids

def run(name,source,deps,start,end):
 f=p/(name+'.lean'); obj=p/(name+'.olean'); receipt=p/(name+'-receipt.json'); log=p/(name+'.log')
 write_once(f,source)
 if receipt.exists():
  d=json.loads(receipt.read_text());assert d['source_sha256']==sha(source)
  if d['exit']==75 and os.getenv('HITTING_RETRY_LOCK')=='1':
   assert not obj.exists() and d['peak_aggregate_RSS_KiB']<65536
   stamp=d['start'].replace(':','').replace('+','-');receipt.rename(p/(name+'-lock-timeout-'+stamp+'.json'));log.rename(p/(name+'-lock-timeout-'+stamp+'.log'))
  else:
   assert d['exit']==0 and d['olean_sha256']==sha(obj.read_bytes());return d
 assert not obj.exists()
 dep_sha={dep:sha((p/(dep+'.olean')).read_bytes()) for dep in deps}
 light=os.getenv('HITTING_LIGHT')=='1'
 if light:assert (start is not None and start==end) or (lite and name in ['TinyImport','HitCore','PureCut','BridgeShell','ProbeVisit','EightFinal'])
 inner='set -eu; date -u +%s.%N >"$2/$3.locked"; source "$1/env.sh"; export TMPDIR="$2/tmp"; cd "$OMA_FC"; exec lake env bash -c \'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j 1 -M 4096 -s 32768 -R "$1" -o "$1/$2.olean" "$1/$2.lean"\' bash "$2" "$3"'
 if direct:
  fc=rt/'formal-conjectures';mf=json.loads((fc/'lake-manifest.json').read_text());lib=lambda root:root/'.lake/build/lib/lean';pkg=fc/mf['packagesDir'];dirs=[p,lib(fc),*[lib(pkg/d['name']) for d in mf['packages'] if lib(pkg/d['name']).is_dir()]];lean=rt/'lean-4.33.1-linux/bin/lean'
  assert (lib(pkg/'mathlib')/'Mathlib/Tactic/FinCases.olean').is_file() and lean.is_file()
  assert all(':' not in str(path) and ' ' not in str(path) and '"' not in str(path) for path in [lean,*dirs]);search=':'.join(map(str,dirs))
  inner='set -eu; date -u +%s.%N >"$2/$3.locked"; export TMPDIR="$2/tmp"; export LEAN_PATH="'+search+'"; exec "'+str(lean)+'" -j 1 -M 4096 -s 32768 -R "$2" -o "$2/$3.olean" "$2/$3.lean"'
 if light:inner=inner.replace('-M 4096','-M 3072')
 args=['flock','--shared' if light else '--exclusive','--timeout','120','--conflict-exit-code','75',str(rt/'runtime.lock'),'timeout','--kill-after=2s','60s','bash','-c',inner,'bash',str(rt),str(p),name]
 d={'name':name,'checked_first_chunk':start,'checked_last_chunk':end,'source_sha256':sha(source),'source_bytes':len(source),'imported_private_olean_sha256':dep_sha,'standalone_sha256':sha(stand),'command':args,'start':utc(),'official_H4_check':False}
 t=time.monotonic(); peak=0; samples=[]; next_sample=0; provisional=p/(name+'-running.json');save(provisional,d)
 with log.open('wb') as out:
  proc=subprocess.Popen(args,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
  while proc.poll() is None:
   val,ids=rss(proc.pid);peak=max(peak,val)
   if time.monotonic()>=next_sample:
    sample=[]
    for pid in ids:
     try:
      prefix,rest=Path(f'/proc/{pid}/stat').read_text().rsplit(') ',1);a=rest.split();c=prefix.split(' (',1)[1];sample.append([c,a[0],(int(a[11])+int(a[12]))/os.sysconf('SC_CLK_TCK'),int(a[9]),int(a[21])*os.sysconf('SC_PAGE_SIZE')//1024])
     except (OSError,ValueError,IndexError):pass
    samples.append([round(time.monotonic()-t,1),sample]);next_sample=time.monotonic()+3

   if val>4718592:
    for pid in sorted(ids,reverse=True):
     try:os.kill(pid,signal.SIGKILL)
     except ProcessLookupError:pass
    d['killed_by_rss_guard']=True;break
   time.sleep(.20)
  rc=proc.wait()
 d.update({'end':utc(),'exit':rc,'seconds':round(time.monotonic()-t,3),'peak_aggregate_RSS_KiB':peak,'log_sha256':sha(log.read_bytes()),'olean_sha256':sha(obj.read_bytes()) if rc==0 and obj.exists() else None})
 if (p/(name+'.locked')).exists():
  locked=float((p/(name+'.locked')).read_text());d['acquired_lock_utc']=datetime.fromtimestamp(locked,timezone.utc).isoformat();d['lock_wait_seconds']=round(locked-datetime.fromisoformat(d['start']).timestamp(),3);d['checker_seconds']=round(datetime.fromisoformat(d['end']).timestamp()-locked,3)
 if rc==0:assert d['olean_sha256']
 save(p/(name+'-process.json'),{'columns':['command','state','CPU_seconds','major_faults','RSS_KiB'],'samples':samples});save(receipt,d);provisional.unlink();print(name,rc,d['seconds'],peak,flush=True)
 if rc:print(log.read_text()[-1600:],flush=True);raise SystemExit(rc)
 return d

if __name__=='__main__':
 lane_guard=(p/'runner.lock').open('a+b');fcntl.flock(lane_guard,fcntl.LOCK_EX)
 arg=sys.argv[1]
 if arg=='tiny':run('TinyImport',newheader+b'\n#check Nat.testBit\n',[],None,None)
 elif arg=='pure':run('PureCut',pure_source,[],None,None)
 elif arg=='bridge':run('BridgeShell',bridge_source,['PureCut'],None,None)
 elif arg=='core':run('HitCore',buildcore,[],None,None)
 elif arg=='probe':
  probe=(lane/'Probe250.lean').read_bytes();body=probe[probe.index(b'private def probeData'):];dep='PureCut' if split else 'HitCore';run('ProbeVisit',f'import {dep}\nnamespace GreenHitting\n'.encode()+body,[dep],None,None)
 elif arg=='final':
  prev=sys.argv[2];deps=[prev,'BridgeShell'] if split else [prev];run('EightFinal',(''.join('import '+dep+'\n' for dep in deps)).encode()+op+trail,deps,None,None)
 else:
  start,end=map(int,sys.argv[1:3]);new=f'HitFrom{start:03}To{end:03}'
  if start==0:prev='PureCut' if split else 'HitCore'
  else:
   rs=[json.loads(f.read_text()) for f in p.glob('*-receipt.json')]; predecessors=[d['name'] for d in rs if d['exit']==0 and d['checked_last_chunk']==start-1];assert len(predecessors)==1;prev=predecessors[0]
  assert 0<=start<=end<221
  src=('import '+prev+'\n').encode()+op+b''.join(items[start:end+1])+cl
  run(new,src,[prev],start,end)
