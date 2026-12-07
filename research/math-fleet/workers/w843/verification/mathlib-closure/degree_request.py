"""Find and restore only DoubleCounting's additional official cache closure."""
import hashlib,json,os,shutil,subprocess,tempfile,time,urllib.request
from pathlib import Path
root=Path(__file__).resolve().parent;math=root/'mathlib';tool=root.parent/'toolchain/lean-4.33.1-linux/bin'
mod='Mathlib.Combinatorics.Enumerative.DoubleCounting'
pkg=[p for p in (math/'.lake/packages').iterdir() if p.is_dir()]
env={**os.environ,'LEAN_PATH':(root/'env-path.txt').read_text().strip(),'LEAN_SRC_PATH':os.pathsep.join(map(str,[math,*pkg,tool.parent/'src/lean'])),'PATH':str(tool)+os.pathsep+os.environ['PATH']}
out=root/'doublecount-official.tsv';err=root/'doublecount-official.err'
if not out.exists() or not out.read_bytes().endswith(b'\n'):
 with out.open('wb') as of,err.open('wb') as ef:
  proc=subprocess.run([tool/'lean','-j1','--run',root/'CacheTarget.lean',mod],cwd=math,env=env,stdout=of,stderr=ef,timeout=550)
 if proc.returncode:raise RuntimeError((proc.returncode,err.read_text()[:300]))
raw=out.read_text().splitlines();parts=[line.split('\t') for line in raw]
assert parts and all(len(r)==3 and r[0]==mod for r in parts)
orig={m:f for row in json.loads((root/'authoritative-closure.json').read_bytes()).values() for m,f in row.items()}
extra={m:f for _,m,f in parts if m not in orig}
assert set(extra)==set(json.loads((root/'degree-source-delta.json').read_bytes())[mod])
prefix='https://lakecache.blob.core.windows.net/mathlib4-master/f/'
data={}
for m,fn in extra.items():
 req=urllib.request.Request(prefix+fn,headers={'User-Agent':'math-fleet-w843/1.0'})
 with urllib.request.urlopen(req,timeout=30) as r:binary=r.read()
 assert binary[:4]==b'LTR3';data[m]=(fn,binary)
print('official hashes and compressed volumes',len(parts),len(extra),sum(len(b) for f,b in data.values()),flush=True)
report={'module':mod,'new_hashes_computed':len(parts),'seeded_original_hashes':len(orig),'new':{},'status':'official hash data recovered'}
for name,(fn,binary) in data.items():
 report['new'][name]={'file':fn,'bytes':len(binary),'sha256':hashlib.sha256(binary).hexdigest()}
(root/'doublecount-delta.json').write_text(json.dumps(report,indent=2)+'\n')
with tempfile.TemporaryDirectory(dir=root) as work:
 tmp=Path(work);stage=tmp/'extracted';stage.mkdir()
 for name,(fn,binary) in data.items():
  arc=tmp/fn;arc.write_bytes(binary)
  subprocess.run([tool/'leantar','-x',arc],cwd=stage,check=True,stdout=subprocess.DEVNULL)
  trace_name=binary[12:312].split(b'\0')[0].decode();trace=stage/trace_name
  assert trace.is_file() and json.loads(trace.read_bytes())['depHash']==f"{int.from_bytes(binary[4:12],'little'):016x}"
  assert all(trace.with_suffix(ext).is_file() for ext in ('.olean','.olean.private','.olean.server','.ir'))
  report['new'][name]['trace']=str(math/trace_name)
 staged=[p for p in stage.rglob('*') if p.is_file()]
 report['staged_bytes']=sum(p.stat().st_size for p in staged)
 report['disk_free_after_staging']=shutil.disk_usage(root).free
 (root/'doublecount-delta.json').write_text(json.dumps(report,indent=2)+'\n')
 print('measured new bytes',report['staged_bytes'],'available MiB',report['disk_free_after_staging']//1024**2,flush=True)
 if report['disk_free_after_staging']<105*1024**2:raise SystemExit('Shared scratch currently below the agreed working range; the verified measured size is recorded.')
 for p in staged:
  dest=math/p.relative_to(stage);dest.parent.mkdir(parents=True,exist_ok=True);os.replace(p,dest)
 for rec in report['new'].values():
  trace=Path(rec['trace']);assert all(trace.with_suffix(ext).is_file() for ext in ('.olean','.olean.private','.olean.server','.ir'))
report['status']='installed'
(root/'doublecount-delta.json').write_text(json.dumps(report,indent=2)+'\n')
print('installed',len(extra),'full modules',flush=True)
