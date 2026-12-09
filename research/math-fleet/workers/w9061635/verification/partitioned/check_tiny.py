from pathlib import Path
import fcntl,os,subprocess,hashlib,json,time,shutil
p=Path('verification/w9061635-kernel').resolve();lock=(p/'replay/running.lock').open('a');print('waiting for active checker to release the kernel slot',flush=True);fcntl.flock(lock,fcntl.LOCK_EX);out=p/'replay-minimal'
if len((out/'verified.ndjson').read_text().splitlines())==176:raise SystemExit(0)
tiny=p/'tiny'; hot=Path('/dev/shm/w9061635-tiny-native');hot.mkdir(exist_ok=True);binary=p.parents[1]/'e1052-20261208/kernel-complete/lean-4.33.1-linux/bin/lean'
base=dict(os.environ,LD_LIBRARY_PATH='/dev/shm/w50-4331-elf',LEAN_PATH=f'{hot}:/dev/shm/w9061635-replay-cache:{p/"lowmem"}:/dev/shm/w50-4331-init')
all_decls=[x for x in (p/'FullPartition.lean').read_text().splitlines() if x.startswith('theorem c') and ' : ModularSearch.holds ' in x];assert len(all_decls)==3407
probe='prelude\nimport TinyTree\nnamespace TinyA059958.SearchPartitions\n'+all_decls[959]+'\nend TinyA059958.SearchPartitions\n#print axioms TinyA059958.SearchPartitions.c959\n';(tiny/'TinyProbe.lean').write_text(probe)
fs=['TinyTree','TinyBridge','TinyProbe'];records=[]
for n in fs:
 data=(tiny/(n+'.lean')).read_bytes();(hot/(n+'.lean')).write_bytes(data);c=[str(binary),'-j1','-DElab.async=false','-M','1200','-o',n+'.olean',n+'.lean']
 for attempt in range(4):
  t=time.monotonic();r=subprocess.run(c,cwd=hot,env=base,capture_output=True,text=True);print(n,r.returncode,round(time.monotonic()-t,3),r.stdout,r.stderr,flush=True)
  if r.returncode==0:
   o=hot/(n+'.olean');b=o.read_bytes();assert b.startswith(b'olean'+bytes([2])) and len(b)>128
   rec={'name':n,'command':c,'stdout':r.stdout+r.stderr,'exitCode':0,'elapsedSeconds':round(time.monotonic()-t,3),'sourceSHA256':hashlib.sha256(data).hexdigest(),'objectSHA256':hashlib.sha256(b).hexdigest(),'objectBytes':len(b)}
   records.append(rec);(tiny/'receipts.json').write_text(json.dumps(records,indent=2)+'\n');shutil.copyfile(o,tiny/o.name);break
  if r.returncode != -9 or attempt==3:raise SystemExit(1)
  time.sleep(5)
