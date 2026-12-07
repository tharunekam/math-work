import base64,datetime as dt,hashlib,json,os,pathlib,subprocess,time
root=pathlib.Path.cwd();base=root/"whole-adjacent-strip";data=base/"data";kern=data/"kernel";sources=base/"sources";build=base/"build";kern.mkdir(parents=True,exist_ok=True);build.mkdir(exist_ok=True);fc=root/"formal-clean-bsd"
def digest(b):return hashlib.sha256(b).hexdigest()
def fetch(dest,oid,h=None):
 if dest.exists():
  b=dest.read_bytes()
 else:
  obj=json.loads(subprocess.check_output(["gh","api","repos/tharunekam/math-work/git/blobs/"+oid]));b=base64.b64decode(obj['content']);dest.write_bytes(b)
 assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==oid and (not h or digest(b)==h),(dest,oid)
inputs={'generate-strip.py':'036a598cfb025c08218afe481b797af29dc61ab9','check-strip.py':'21940092ada1f874f1158d6b5f162f7fdba9c318','PrattCore.lean':'01696204be6709e005c36f33a22e97a8bc188738','SquareCertificate.lean':'817b140bab29b2091ebe2b642cae0c63b968a2cc','AdjacentCertificate.lean':'b9d1382e8bf5eff21412897261e2be48bf383058'}
for name,oid in inputs.items():fetch(kern/name,oid)
fetch(data/'lucas-certificates.txt.gz','96f72ef259f06e6004d067dd9a1978c9b303f7ea','6b454b94b86885af646fbeba837f1b226fb857dd0cfa4ea8dac0ba1c3f9e0aa5');fetch(data/'index-pairs.txt','830ebe0967b7df88f282177f64dde49f24725dd5')
if not (sources/'manifest.json').exists():
 stage=base/('sources-generating-'+str(os.getpid()));subprocess.run(['python3',str(kern/'generate-strip.py'),str(stage),'--adjacent','--data-dir',str(data)],check=True);stage.rename(sources)
assert digest((sources/'manifest.json').read_bytes())=='50ed834fcbfadf770ec1a583f3900ce684a21d30c5adc4f78ba2398a09eed095'
manifest=json.loads((sources/'manifest.json').read_text());assert manifest['root_count']==148925 and manifest['start']==23 and manifest['stop']==2000001 and manifest['lucas_nodes']==288788 and len(manifest['order'])==1062
print('INPUT VERIFIED; waiting for the existing prime-square strip to finish its run',flush=True)
import fcntl
with open(root/'w47-whole-strip.lock','a') as prior:
 fcntl.flock(prior.fileno(),fcntl.LOCK_EX)
print('STARTING ADJACENT PROOFS',flush=True)
lean=next(pathlib.Path('/home/codespace/.cache/w9061567-verification').glob('**/bin/lean'));env=dict(os.environ,PATH=str(lean.parent)+':'+os.environ['PATH'],MALLOC_ARENA_MAX='1',LEAN_NUM_THREADS='1')
paths=subprocess.check_output([str(lean.parent/'lake'),'env','printenv','LEAN_PATH'],cwd=fc,env=env,text=True).strip();env['LEAN_PATH']=':'.join(str((fc/k).resolve()) for k in paths.split(':') if k)
prefix='research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/pointwise-square-plus-two/adjacent-window/kernel/full'
sentfile=base/'archived.json';sent=set(json.loads(sentfile.read_text())) if sentfile.exists() else set()
def publish(final=False):
 added=[]; files=[]
 for n in ['PrattCore','SquareCertificate','AdjacentCertificate']+manifest['order']:
  if n in sent:continue
  f=build/(n+'.json');l=build/(n+'.log')
  if not f.is_file() or not l.is_file():continue
  j=json.loads(f.read_text())
  if not j.get('accepted'):continue
  assert digest(l.read_bytes())==j['log_sha256']
  if n in manifest['modules']:
   src=sources/(n+'.lean');assert digest(src.read_bytes())==manifest['modules'][n]['sha256'];files.append([prefix+'/sources/'+n+'.lean',src.read_text()])
  files.append([prefix+'/verification/'+n+'.json',f.read_text()]);files.append([prefix+'/verification/'+n+'.log',l.read_text()]);added.append(n)
 if final:
  f=build/'strip-receipt.json';assert f.is_file() and len(sent)+len(added)==len(manifest['order'])+3;files.append([prefix+'/verification/complete.json',f.read_text()])
 if not files:return
 packet=base/'strip-progress-packet.json';packet.write_text(json.dumps(dict(branch='research/math-fleet/w47',files=files,message=('A154258: verify all 148,925 primes strictly between adjacent squares at represented roots, 0 sorry' if final else 'A154258: stock-check '+str(len(added))+' further adjacent-square certificate modules, 0 sorry'))));subprocess.run(['flock','archive.lock','python3','record.py',str(packet)],check=True);sent.update(added);sentfile.write_text(json.dumps(sorted(sent)))
with (base/'execution.log').open('a') as stream:
 cmd=['python3','-u',str(kern/'check-strip.py'),str(sources),str(build),'--pratt',str(kern/'PrattCore.lean'),'--core',str(kern/'SquareCertificate.lean'),'--adjacent-core',str(kern/'AdjacentCertificate.lean'),'--mathlib',str(fc/'.lake/packages/mathlib'),'--lean',str(lean),'--jobs','2'];print('RUN',cmd,flush=True);process=subprocess.Popen(cmd,cwd=fc,env=env,stdout=stream,stderr=subprocess.STDOUT)
 mark=time.monotonic()
 while process.poll() is None:
  if time.monotonic()-mark>=900:publish();mark=time.monotonic()
  time.sleep(12)
 if process.returncode:publish();raise SystemExit(process.returncode)
 publish(final=True);print('COMPLETE',len(sent),flush=True)
