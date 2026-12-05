"""Build and round-trip the binary Git patch against the previously authenticated original source tree."""
from pathlib import Path
import hashlib,json,subprocess,gzip,tempfile
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
rec=json.loads((D/'r-independent.json').read_bytes())
old=gzip.decompress((R/'complete-checked/r.ptree.gz').read_bytes());new=gzip.decompress((D/'r.ptree.gz').read_bytes())
assert sha(old)==rec['source_sha256'] and sha(new)==rec['projected_sha256']
with tempfile.TemporaryDirectory() as raw:
 d=Path(raw);subprocess.run(['git','init','-q',str(d)],check=True)
 f=d/'frontier6.ptree';f.write_bytes(old)
 subprocess.run(['git','-C',str(d),'add','frontier6.ptree'],check=True);f.write_bytes(new)
 patch=subprocess.check_output(['git','-C',str(d),'diff','--binary','--full-index','--','frontier6.ptree'])
 assert b'GIT binary patch' in patch and b'delta ' in patch
 f.write_bytes(old);subprocess.run(['git','-C',str(d),'apply','--check','--binary','-'],input=patch,check=True)
 subprocess.run(['git','-C',str(d),'apply','--binary','-'],input=patch,check=True);assert f.read_bytes()==new
 (D/'frontier6-original.patch').write_bytes(patch);report=dict(source=rec['source_sha256'],target=rec['projected_sha256'],patch_sha256=sha(patch),bytes=len(patch),old_le=2*8400253,new_le=2*8373579,removed_original_source_conflicts=13337,removed_original_unit_hint_visits=285494688-284634692,round_trip_verified=True)
 (D/'patch-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
