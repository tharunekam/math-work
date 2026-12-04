"""Advance the split proof chain. Every checker gets a fresh process and the fleet lock."""
from pathlib import Path
import fcntl,json,os,sys,subprocess,time
from run import p,rt,split,save,utc
assert split
base={**os.environ,'HITTING_RETRY_LOCK':'1'}
dist=json.loads((p.parent.parent/'partition.json').read_text())['distribution']
def available(mode):
 with (rt/'runtime.lock').open('rb') as f:
  try:fcntl.flock(f,mode|fcntl.LOCK_NB);return True
  except BlockingIOError:return False
def call(args,light):
 e={**base,'HITTING_LIGHT':str(int(light))};return subprocess.run([sys.executable,str(p.parent/'run.py'),*args],env=e).returncode
def get(n):return json.loads((p/(n+'-receipt.json')).read_text())
def status(k,payload):save(p/'driver-progress.json',{'at':utc(),'chunks_verified':k,**payload})
first=get('HitFrom000To000');assert first['exit']==0 and first['checker_seconds']<45 and first['peak_aggregate_RSS_KiB']<4718592
k=1;last='HitFrom000To000';max_count=2;nodecap=600
while k<221:
 initial=k
 while k<221:
  found=[json.loads(f.read_text()) for f in p.glob(f'HitFrom{k:03}To*-receipt.json')];done=[d for d in found if d['exit']==0]
  if not done:break
  assert len(done)==1;d=done[0];k=d['checked_last_chunk']+1;last=d['name']
 if k>=221:break
 ex=available(fcntl.LOCK_EX)
 if not ex and not available(fcntl.LOCK_SH):status(k,{'status':'waiting for runtime lock'});time.sleep(5);continue
 end=k
 if ex:
  while end+1<221 and end-k+1<max_count and sum(dist[k:end+2])<=nodecap:end+=1
 name=f'HitFrom{k:03}To{end:03}';old=p/(name+'-receipt.json')
 if old.exists() and get(name)['exit']!=75:status(k,{'status':'checker stopped','module':name,'exit':get(name)['exit']});raise SystemExit(1)
 status(k,{'status':'checking','module':name,'nodes':sum(dist[k:end+1]),'lock':'shared' if end==k else 'exclusive'})
 rc=call([str(k),str(end)],end==k)
 if rc==75:
  status(k,{'status':'lock timed out','module':name});time.sleep(5);continue
 if rc:
  status(k,{'status':'checker stopped','module':name,'exit':rc});raise SystemExit(rc)
 d=get(name);assert d['peak_aggregate_RSS_KiB']<=4718592;last=name;k=end+1
 if end>initial and d['checker_seconds']>=45:max_count=1
 if end>initial and d['checker_seconds']<28 and d['peak_aggregate_RSS_KiB']<3500000:max_count=3;nodecap=800
 status(k,{'status':'group verified','last':name,'seconds':d['checker_seconds']})
for args in [('bridge',),('final',last)]:
 rc=call(args,True)
 if rc:status(k,{'status':'checker stopped','stage':args[0],'exit':rc});raise SystemExit(rc)
status(k,{'status':'final verifier exited 0','final':'EightFinal'})
