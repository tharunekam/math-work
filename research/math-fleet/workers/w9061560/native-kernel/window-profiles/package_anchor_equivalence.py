"""Bind the checked full registered-endpoint iff and the exact finite seed composition."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,io,json,tarfile

D=Path(__file__).resolve().parent;out=D.parent/'balanced-repaired'
files={};rows={}
for n in ['CollapseSeeds','AnchorEquivalence','ExactFiniteEquivalence']:
 src=D/(n+'.lean');obj=D/(n+'.olean');rp=D/'kernel-receipts'/(n+'.json');r=json.loads(rp.read_bytes())
 assert r['status']==0 and not r['stderr'] and 'warning:'not in r['stdout']and'sorryAx'not in r['stdout']
 assert r['source_sha256']==hashlib.sha256(src.read_bytes()).hexdigest()and r['olean_sha256']==hashlib.sha256(obj.read_bytes()).hexdigest()
 files[n+'.lean']=src;files['kernel-receipts/'+n+'.json']=rp
 rows[n]={'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'axioms':r['stdout'],'time_seconds':r['time_seconds'],'max_rss_kb':r['max_rss_kb']}
files['emit_collapse.py']=D/'emit_collapse.py'
b=io.BytesIO()
with tarfile.open(fileobj=b,mode='w',format=tarfile.USTAR_FORMAT)as t:
 for name,p in sorted(files.items()):
  data=p.read_bytes();e=tarfile.TarInfo(name);e.size=len(data);e.mtime=0;e.mode=0o644;t.addfile(e,io.BytesIO(data))
path=out/'registered-anchor-equivalence.tar.gz';path.write_bytes(gzip.compress(b.getvalue(),mtime=0,compresslevel=9))
with tarfile.open(path)as t:
 for n,p in files.items():assert t.extractfile(n).read()==p.read_bytes()
record={'verified_at':datetime.now(timezone.utc).isoformat(),'target':'Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4','native_exact_iff':'OMA.GreenP110Replay.registered_iff_fixed_coloring','geometric_iff':'OMA.GreenP110Replay.five_anchor_iff_registered','fifteen_seed_composition':'OMA.GreenP110Replay.close_six_anchor_state','lean_version':r['lean_version'],'checks':rows,'artifact_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'dependency_archive':'Green-H2-residual-and-endpoint.tar.gz','note':'These are unconditional checked equivalences between the exact copied registered endpoint and the finite propositions. Their directions consume the indicated finite proof as a hypothesis.'}
(out/'registered-anchor-equivalence.json').write_text(json.dumps(record,indent=2)+'\n')
s=json.loads((out/'STATE-all-windows.json').read_bytes());s['updated_at']=record['verified_at'];s['step']='exact_registered_endpoint_iff_fixed_coloring_compiled'
s['native_kernel']['registered_equivalence']=record
s['native_kernel']['original_packet_probe']={'result':'The original first-red80 subtree evaluation was externally interrupted; its source has no kernel acceptance receipt. Independent bounded geometric module replay continues.','max_rss_kb':786436,'status':-9}
s['publication_live_guard']='publication/green-live-0242.json';s['latest_complete_worker_audit']='publication/worker-p110-0246.json'
(out/'STATE-native-equivalence.json').write_text(json.dumps(s,indent=2,sort_keys=True)+'\n')
print(path.stat().st_size,record['artifact_sha256'])
