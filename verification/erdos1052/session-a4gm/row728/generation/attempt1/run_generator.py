from pathlib import Path
import datetime as dt, hashlib, json, os, signal, subprocess, time
ROOT=Path(__file__).resolve().parent
REPORT=ROOT/'generation-attempt1'
REPORT.mkdir(exist_ok=False)
BIN=ROOT.parent/'elan/toolchains/leanprover--lean4---v4.33.1/bin'
H3=Path('/workspace/scratch/423311be99f4/tools-runtime/h3')
SOURCE=ROOT/'verification/erdos1052/session-a4gm/row728/generation/GenerateRow728.lean'
EXPECTED='07b4d3da3cac2b28874f75db599aad311b0193540dc1a564aba2ec84e01db36f'
VERSION='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(SOURCE)==EXPECTED
(REPORT/'GenerateRow728.lean').write_bytes(SOURCE.read_bytes())
(REPORT/'run_generator.py').write_bytes(Path(__file__).read_bytes())
env=dict(os.environ,LEAN_PATH=str(H3),LEAN_NUM_THREADS='1',ELAN_TOOLCHAIN='leanprover/lean4:v4.33.1')
env.pop('LEAN_SRC_PATH',None);env.pop('LEAN_SYSROOT',None)
env['PATH']=str(BIN)+os.pathsep+env.get('PATH','')
receipt={'session_id':'sess-20261214-0603-a4gm','claim_commit':'4b348dc5ab605a120d4fa4de85095d257e9b871b','source_commit':'20f8468a6020090d04729e5e19a282c1af3fece4','status':'IN_PROGRESS_UNTRUSTED_WITNESS_GENERATION','accepted_row':False,'proof_execution':False,'source_sha256':sha(SOURCE),'runner_sha256':sha(__file__),'started_utc':dt.datetime.now(dt.timezone.utc).isoformat(),'limits':{'lean_heap_mib':2800,'rss_limit_mib':3500,'timeout_seconds':300,'rss_poll_seconds':0.05},'commands':[],'imports':{}}
for m in ['PureNumericDefault','lemmas.H3ResidualF2f3.Composition','lemmas.H3SegmentedF2f3.Adapter','lemmas.E1052SessionA4gm.Expand','lemmas.E1052SessionA4gm.PackedAdvance']:
 p=H3/Path(*m.split('.')).with_suffix('.olean')
 receipt['imports'][m]={'object_sha256':sha(p),'bytes':p.stat().st_size}
def save():
 p=REPORT/'receipt.json.tmp';p.write_text(json.dumps(receipt,indent=2)+'\n');p.replace(REPORT/'receipt.json')
def rss(pgid):
 total=0
 for p in Path('/proc').glob('[0-9]*'):
  try:
   if int((p/'stat').read_text().rpartition(') ')[2].split()[2])==pgid:
    total+=next((int(s.split()[1]) for s in (p/'status').read_text().splitlines() if s.startswith('VmRSS:')),0)
  except (OSError,ValueError,IndexError): pass
 return total
def cleanup(p):
 try: os.killpg(p.pid,signal.SIGTERM)
 except ProcessLookupError: pass
 try: p.wait(timeout=5)
 except subprocess.TimeoutExpired:
  try: os.killpg(p.pid,signal.SIGKILL)
  except ProcessLookupError: pass
  p.wait(timeout=5)
 try: os.killpg(p.pid,signal.SIGKILL)
 except ProcessLookupError: pass
def stop(signum,frame): raise KeyboardInterrupt('Signal '+str(signum))
signal.signal(signal.SIGINT,stop);signal.signal(signal.SIGTERM,stop)
def run(label,argv):
 record={'label':label,'argv':[str(x) for x in argv],'cwd':str(ROOT),'started_utc':dt.datetime.now(dt.timezone.utc).isoformat(),'peak_sampled_rss_kib':0,'timed_out':False,'memory_limit_hit':False,'interrupted':False}
 receipt['commands'].append(record);save()
 p=None;start=time.monotonic()
 try:
  with (REPORT/(label+'.stdout')).open('wb') as out,(REPORT/(label+'.stderr')).open('wb') as err,(REPORT/(label+'.rss.jsonl')).open('w') as samples:
   p=subprocess.Popen(record['argv'],cwd=ROOT,env=env,stdout=out,stderr=err,start_new_session=True)
   record['pid']=p.pid;save()
   while p.poll() is None:
    elapsed=time.monotonic()-start;memory=rss(p.pid)
    record['peak_sampled_rss_kib']=max(record['peak_sampled_rss_kib'],memory)
    samples.write(json.dumps({'seconds':elapsed,'rss_kib':memory})+'\n');samples.flush()
    record['timed_out']=elapsed>300;record['memory_limit_hit']=memory>3500*1024
    if record['timed_out'] or record['memory_limit_hit']:
     cleanup(p);break
    time.sleep(0.05)
   p.wait()
 except BaseException:
  record['interrupted']=True
  raise
 finally:
  if p is not None: cleanup(p);record['exit_code']=p.returncode
  record['wall_seconds']=time.monotonic()-start
  for suffix in ['stdout','stderr','rss.jsonl']:
   path=REPORT/(label+'.'+suffix)
   if path.exists(): record[suffix]={'sha256':sha(path),'bytes':path.stat().st_size,'file':path.name}
  save();print(json.dumps(record),flush=True)
 assert record.get('exit_code')==0 and not record['timed_out'] and not record['memory_limit_hit'] and not record['interrupted']
 return (REPORT/(label+'.stdout')).read_text(),(REPORT/(label+'.stderr')).read_text()
try:
 out,err=run('version',[BIN/'lean','--version']);assert out.strip()==VERSION and not err
 out,err=run('generate',[BIN/'lean','-j1','-DElab.async=false','-DwarningAsError=true','-M2800','--run',SOURCE,REPORT/'Checkpoints.lean',REPORT/'checkpoints.json']);assert not err
 assert sha(SOURCE)==EXPECTED
 metadata=json.loads((REPORT/'checkpoints.json').read_text())
 assert metadata['status']=='UNTRUSTED_WITNESSES_ONLY' and metadata['packet_index']==728 and metadata['original_table_index']==729 and metadata['base']==21893 and metadata['cut_exponent']==47 and metadata['initial_packed_instructions']==879
 assert metadata['checkpoints'][-1]['pending_count']==0 and metadata['checkpoints'][-1]['word_decimal']=='0'
 receipt['status']='GENERATED_UNTRUSTED_WITNESSES_ONLY';receipt['exit_code']=0
 receipt['outputs']={n:{'sha256':sha(REPORT/n),'bytes':(REPORT/n).stat().st_size} for n in ['Checkpoints.lean','checkpoints.json']}
 receipt['segments']=metadata['segments'];receipt['total_fuel_budget']=metadata['total_fuel_budget']
except BaseException as exc:
 receipt['status']='GENERATION_FAILED';receipt['error']=repr(exc);receipt['exit_code']=1
finally:
 receipt['finished_utc']=dt.datetime.now(dt.timezone.utc).isoformat();save()
print(json.dumps({'status':receipt['status'],'segments':receipt.get('segments'),'total_fuel_budget':receipt.get('total_fuel_budget'),'error':receipt.get('error')}),flush=True)
raise SystemExit(receipt['exit_code'])
