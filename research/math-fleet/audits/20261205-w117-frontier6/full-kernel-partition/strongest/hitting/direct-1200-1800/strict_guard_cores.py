"""Reduce all 92 previously archived signed 278-cell source tapes without modifying one ordinal."""
from pathlib import Path
import gzip,hashlib,json,zipfile,subprocess,sys
here=Path(__file__).resolve().parent;r=next(x for x in here.parents if (x/'input/inputs/formula.cnf').exists());t=Path('/dev/shm/w117-92-guard-cores');t.mkdir(exist_ok=True)
prog=t/'discover158.cjs';raw=prog.read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes(1)+raw).hexdigest()=='e713d22c6d9f229caf3cdc2eca7cf905fd906d2e'
out=here/'strict-cores';out.mkdir(exist_ok=True);witness=t/'tapes';witness.mkdir(exist_ok=True)
roster=r/'full-kernel-partition/strongest/historical-six/projected-units/catalogue14/secondary/source-guards.json.gz'
rr=gzip.decompress(roster.read_bytes());assert hashlib.sha256(rr).hexdigest()=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612';(t/'roots.json').write_bytes(rr)
allfiles={}
for a in sorted(here.glob('checkpoint-*.zip')):
 with zipfile.ZipFile(a)as z:
  assert not z.testzip()
  for n in z.namelist():
   if not n.endswith('.u16.gz'):continue
   rid=int(n.split('.')[0]);assert rid not in allfiles;meta=json.loads(z.read(str(rid)+'.json'));data=z.read(n);src=gzip.decompress(data);assert hashlib.sha256(src).hexdigest()==meta['original_ordinal_sha256'];(witness/n).write_bytes(data);allfiles[rid]=(len(src),witness/n)
assert len(allfiles)==92 and sum(l//2 for l,p in allfiles.values())==1038429
pending=[p for l,p in sorted(allfiles.values()) if not(out/(p.name.split('.')[0]+'.json')).is_file()]
if pending:
 for j in range(0,len(pending),3):
  subprocess.run(['node','--max-old-space-size=160',str(prog),str(r/'input/inputs/formula.cnf'),str(t/'roots.json'),str(out),*map(str,pending[j:j+3])],check=True)
