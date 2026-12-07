"""Rebuild the two original Boolean refutations and check their Lean proofs serially."""
from pathlib import Path
import base64, hashlib, io, json, os, re, shutil, struct, subprocess, sys, time, zipfile
from ball_cnf import check_proof, model
from emit_lean import generate

HERE=Path(__file__).resolve().parent
OUT=Path(sys.argv[1]).resolve()
OUT.mkdir(exist_ok=True,parents=True)
LEAN=Path(shutil.which('lean.exe') or shutil.which('lean')).resolve()
EXPECTED='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
STANDARD={'propext','Classical.choice','Quot.sound'}
def digest(data): return hashlib.sha256(data).hexdigest()
def write(name,data): (OUT/name).write_bytes(data)
version=subprocess.check_output([str(LEAN),'--version']).decode().strip()
assert '4.33.1' in version and EXPECTED in version, version
print(version,flush=True)
archive=base64.b64decode((HERE/'ball-unsat.zip.b64').read_bytes())
expected=json.loads((HERE/'verified-traces.json').read_bytes())
assert len(archive)==expected['size'] and digest(archive)==expected['sha256']
modules=['UnitResolution','BallModel','BallLabels']
exports={
 'UnitResolution':['W402.UnitResolution.inference_sound','W402.UnitResolution.database_sound'],
 'BallModel':['W402.BallModel.rule_sound'],
 'BallLabels':['W402.BallLabels.pair_identity','W402.BallLabels.read_internal','W402.BallLabels.Table.to_model'],
 'TenSlotGraph':['W402.BallLabels.no_ten_slot_model'],
 'OpenBall':['W402.BallOpen.no_model'],
 'TriangleBall':['W402.BallTriangle.no_model'],
}
for name in modules: shutil.copyfile(HERE/(name+'.lean'),OUT/(name+'.lean'))
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 assert z.testzip() is None
 for tag,name,tri in [('open','Open',False),('triangle','Triangle',True)]:
  _,clauses=model(tri)
  raw=z.read(tag+'.lrat')
  cnf=z.read(tag+'.cnf')
  anchored=expected['files'][tag]
  assert digest(raw)==anchored['lrat_sha256'] and digest(cnf)==anchored['cnf_sha256']
  steps,needed=check_proof(list(clauses),raw.decode())
  assert len(steps)==anchored['inferences_checked']
  core=z.read(tag+'-core.json')
  assert digest(core)==anchored['core_sha256']
  modules+=generate(json.loads(core),OUT,name)
shutil.copyfile(HERE/'TenSlotGraph.lean',OUT/'TenSlotGraph.lean')
modules.append('TenSlotGraph')
env=dict(os.environ,LEAN_PATH=str(OUT),LEAN_NUM_THREADS='1')
summary=[]
for name in modules:
 source=OUT/(name+'.lean')
 obj=OUT/(name+'.olean')
 obj.unlink(missing_ok=True)
 cmd=[str(LEAN),'-j1','-DwarningAsError=true','-o',obj.name,source.name]
 start=time.monotonic()
 try:
  run=subprocess.run(cmd,cwd=OUT,env=env,capture_output=True,timeout=900)
  status,stdout,stderr=run.returncode,run.stdout,run.stderr
 except subprocess.TimeoutExpired as timeout:
  status,stdout,stderr=124,timeout.stdout or b'',timeout.stderr or b''
 write(name+'.stdout',stdout)
 write(name+'.stderr',stderr)
 text=stdout.decode('utf-8',errors='replace')
 found={}
 for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text):
  found[match.group(1)]=sorted(s.strip() for s in match.group(2).split(',') if s.strip())
 for match in re.finditer(r"'([^']+)' does not depend on any axioms",text):
  found[match.group(1)]=[]
 data=obj.read_bytes() if obj.is_file() else b''
 intact=False
 if len(data)>96:
  lo,hi=struct.unpack_from('<QQ',data,80)
  intact=hi-lo+56==len(data)
 passed=status==0 and intact and set(found)==set(exports.get(name,[])) and all(set(a)<=STANDARD for a in found.values())
 rec=dict(source=source.name,source_sha256=digest(source.read_bytes()),command=cmd,version=version,
  commit=os.getenv('GITHUB_SHA'),seconds=round(time.monotonic()-start,3),exit=status,object_sha256=digest(data) if intact else None,
  stdout_sha256=digest(stdout),stderr_sha256=digest(stderr),axioms=found,passed=passed)
 write(name+'.json',(json.dumps(rec,indent=2)+'\n').encode())
 summary.append(rec)
 write('summary.json',(json.dumps(summary,indent=2)+'\n').encode())
 print(name,status,rec['seconds'],found,passed,flush=True)
 if not passed:
  print(text,stderr.decode('utf-8',errors='replace'),flush=True)
  raise SystemExit(1)
