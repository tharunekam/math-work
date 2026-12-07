"""Read the original hash-bound claim, state, handoff, and tracking blobs for all 279 workers."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,json,re,subprocess
D=Path(__file__).resolve().parents[1];R=D.parent/'dec6-registry';p=R/'next-leaf-reads/worker-claim-object-bindings-0150.json.gz';bindings=json.load(gzip.open(p));t='Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4';parts=t.split('.'); ancestors={'.'.join(parts[:i])for i in range(2,len(parts)+1)if i==2 or parts[i-1].startswith('H')};pat=re.compile(rb'(?<![A-Za-z0-9_])Green14\.W_3_15(?:\.(?:R|H)\d+)*');hits=[];np=0;total=0
proc=subprocess.Popen(['git','--no-lazy-fetch','-C',str(R/'math.git'),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
try:
 for oid,bind in bindings['objects'].items():
  proc.stdin.write((oid+'\n').encode());proc.stdin.flush();o,ty,sz=proc.stdout.readline().split();assert o.decode()==oid and ty==b'blob';b=proc.stdout.read(int(sz));assert proc.stdout.read(1)==b'\n' and hashlib.sha1(b'blob '+sz+b'\0'+b).hexdigest()==oid
  seen=sorted({m.group().decode()for m in pat.finditer(b)});selected=[x for x in seen if x in ancestors or x.startswith(t+'.')]
  if selected:hits.append({'blob':oid,'bindings':bind,'matched_ids':selected,'exact_or_descendant':t in selected or any(x.startswith(t+'.')for x in selected)})
  total+=len(b);np+=len(bind)
finally:proc.stdin.close();assert proc.wait()==0
subject_hits=[]
for ref,subject in bindings['headers']:
 ms=[v.decode()for v in pat.findall(subject.encode())];ss=[v for v in ms if v in ancestors or v.startswith(t+'.')]
 if ss:subject_hits.append([ref,ss])
res={'checked':datetime.now(timezone.utc).isoformat(),'snapshot':'2026-12-07T01:50Z','refs':len(bindings['references']),'source_blobs':len(bindings['objects']),'binding_occurrences':np,'bytes_rehashed':total,'roster_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'matching_tracking_documents':hits,'matching_commit_titles':subject_hits,'target':t}
(D/'publication/worker-p110-0150.json').write_text(json.dumps(res,indent=2)+'\n');print(res['refs'],res['source_blobs'],np,total,'matching documents',len(hits),'unique workers',sorted({w for h in hits for w,path in h['bindings']}),'including exact family',sorted({w for h in hits if h['exact_or_descendant'] for w,path in h['bindings']}))
