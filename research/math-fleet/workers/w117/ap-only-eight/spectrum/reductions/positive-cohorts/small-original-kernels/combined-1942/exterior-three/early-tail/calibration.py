from pathlib import Path
import hashlib,json,subprocess,time
p=Path('/home/agent/w117-ext3-2188');d=p/'historical-tail';base=d/'1933-positive261.u16';g=json.loads((d/'1933-positive261.input.json').read_text())
raw=base.read_bytes();prefix=p/'resume-calibration-prefix.u16';prefix.write_bytes(raw[:-2000]);out=p/'resume-calibration-joined.u16'
t=time.monotonic();r=subprocess.run([str(p/'resume'),str(p/'original.cnf'),str(prefix),str(out),'1001',*map(str,g)],capture_output=True,text=True);assert r.returncode==20 and out.read_bytes()==raw,(r.returncode,r.stdout,r.stderr)
v=json.loads(subprocess.check_output([str(p/'audit'),str(p/'original.cnf'),str(out),*map(str,g)]));assert not v['open']
m=dict(input_words=len(raw)//2-1000,actual_new_words=1000,both_outputs_sha256=hashlib.sha256(raw).hexdigest(),source_sha256=hashlib.sha256((p/'resume.c').read_bytes()).hexdigest(),audit_source=hashlib.sha256((p/'audit.cpp').read_bytes()).hexdigest(),command='./resume original.cnf resume-calibration-prefix.u16 resume-calibration-joined.u16 1001 '+' '.join(map(str,g)),stdout=r.stdout,ordinary_original_source_check=v,elapsed_with_independent_replay=time.monotonic()-t)
(p/'resume-calibration.json').write_text(json.dumps(m)+'\n');print(m,flush=True)
