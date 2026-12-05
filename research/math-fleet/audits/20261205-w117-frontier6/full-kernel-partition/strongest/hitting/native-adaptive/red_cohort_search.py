"""Check small shared all-red premises using the bit-parallel original-only AP search."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile,sys,time
from original_ap_replay import verifier
here=Path(__file__).resolve().parent;source=next(p for p in here.parents if (p/'input/inputs/formula.cnf').exists())/'input/inputs/formula.cnf';root=source.read_bytes();check=verifier(root);H=lambda b:hashlib.sha256(b).hexdigest()
exe=Path('/workspace/scratch/3a5d334baf73/green17-chunks/ap-only/local-recovery/hit-c');q=json.loads((here/'red-cohorts/plan.json').read_bytes());out=here/'red-cohorts';requested=int(sys.argv[1])
for n,m in enumerate(q['motifs'][:requested]):
 name='pure-'+'.'.join(map(str,m['reds']));f=out/(name+'.json')
 if f.exists():continue
 with tempfile.TemporaryDirectory(dir='/dev/shm')as tmp:
  rawp=Path(tmp)/'proof.u16';start=time.monotonic();r=subprocess.run([str(exe),str(source),str(rawp),'1800000',*map(str,m['reds'])],capture_output=True,text=True);obs=dict(guard=m['reds'],conditional_applications=m['ids'],exit=r.returncode,stdout=r.stdout[-400:],stderr=r.stderr[-400:],producer_sha256=H(exe.read_bytes()),elapsed=round(time.monotonic()-start,3),cap=1800000)
  if r.returncode==20:
   b=rawp.read_bytes();obs.update(raw_sha256=H(b),replay=check(b,m['reds']));p=out/(name+'.u16.gz');p.write_bytes(gzip.compress(b,6,mtime=0))
  f.write_text(json.dumps(obs,indent=2)+'\n');print(name,obs['exit'],obs.get('replay'),flush=True)
