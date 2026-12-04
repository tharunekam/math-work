"""Independently replay all bad-place coordinates, actual elliptic rows and norms."""
import sys,subprocess,ast,json,hashlib
from pathlib import Path
mode,gp=sys.argv[1:];D=Path.cwd();out=Path(__file__).resolve().parent/'checkpoint18-replay';out.mkdir(exist_ok=True)
mem,prog={'bits':('245M','local_bits.gp'),'elliptic':('450M','elliptic_places.gp'),'norms':('175M','verify_norms.gp')}[mode]
r=subprocess.run([gp,'-fq','-s',mem,prog],capture_output=True,timeout=3400)
(out/('selmer-'+mode+'-raw.sha256')).write_text(hashlib.sha256(r.stdout).hexdigest()+'\n')
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr[:800])
lines=r.stdout.decode().splitlines()
def check(prefix,file):
 rows=[ast.literal_eval(l.removeprefix(prefix)) for l in lines if l.startswith(prefix)]
 expected=[json.loads(l) for l in Path(file).read_text().splitlines()]
 assert len(rows)==len(expected) and sorted(rows)==sorted(expected),(prefix,len(rows),len(expected))
if mode=='bits':check('UNITPLACE ','unit_local.jsonl')
if mode=='elliptic':check('PLACE ','elliptic_places.jsonl');check('REAL CONSTRAINT ','real_rows.jsonl')
if mode=='norms':assert lines[-1]=='RELATIVE NORM SQUARES 589'
print(mode,'verified')
